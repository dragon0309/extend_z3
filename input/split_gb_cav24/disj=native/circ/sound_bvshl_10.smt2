; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvshl_10.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 28/28/28/28 disj 0/0/0/0 neg 1/0/1/0 other 54/0/54/0; selectors 20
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
(declare-fun fresh_pf11_shift_bit9 () Int)
(declare-fun b () (_ BitVec 10))
(declare-fun a () (_ BitVec 10))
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
(declare-fun fresh_pf12_shift_bit10 () Int)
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
(define-fun let0 () Int fresh_pf11_shift_bit9)
(define-fun let1 () Int 0)
(define-fun let2 () Int 1)
(define-fun let3 () (_ BitVec 1) #b1)
(define-fun let4 () (_ BitVec 10) b)
(define-fun let5 () (_ BitVec 10) a)
(define-fun let6 () (_ BitVec 10) (bvshl let5 let4))
(define-fun let7 () (_ BitVec 1) ((_ extract 9 9) let6))
(define-fun let8 () Bool (= let7 let3))
(define-fun let9 () Int (ite let8 let2 let1))
(define-fun let10 () Bool (= (mod (- let9 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let11 () Int fresh_pf10_shift_bit8)
(define-fun let12 () (_ BitVec 1) ((_ extract 8 8) let6))
(define-fun let13 () Bool (= let12 let3))
(define-fun let14 () Int (ite let13 let2 let1))
(define-fun let15 () Bool (= (mod (- let14 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Int fresh_pf9_shift_bit7)
(define-fun let17 () (_ BitVec 1) ((_ extract 7 7) let6))
(define-fun let18 () Bool (= let17 let3))
(define-fun let19 () Int (ite let18 let2 let1))
(define-fun let20 () Bool (= (mod (- let19 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int fresh_pf8_shift_bit6)
(define-fun let22 () (_ BitVec 1) ((_ extract 6 6) let6))
(define-fun let23 () Bool (= let22 let3))
(define-fun let24 () Int (ite let23 let2 let1))
(define-fun let25 () Bool (= (mod (- let24 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Int fresh_pf7_shift_bit5)
(define-fun let27 () (_ BitVec 1) ((_ extract 5 5) let6))
(define-fun let28 () Bool (= let27 let3))
(define-fun let29 () Int (ite let28 let2 let1))
(define-fun let30 () Bool (= (mod (- let29 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Int fresh_pf6_shift_bit4)
(define-fun let32 () (_ BitVec 1) ((_ extract 4 4) let6))
(define-fun let33 () Bool (= let32 let3))
(define-fun let34 () Int (ite let33 let2 let1))
(define-fun let35 () Bool (= (mod (- let34 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let36 () Int fresh_pf5_shift_bit3)
(define-fun let37 () (_ BitVec 1) ((_ extract 3 3) let6))
(define-fun let38 () Bool (= let37 let3))
(define-fun let39 () Int (ite let38 let2 let1))
(define-fun let40 () Bool (= (mod (- let39 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Int fresh_pf4_shift_bit2)
(define-fun let42 () (_ BitVec 1) ((_ extract 2 2) let6))
(define-fun let43 () Bool (= let42 let3))
(define-fun let44 () Int (ite let43 let2 let1))
(define-fun let45 () Bool (= (mod (- let44 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Int fresh_pf3_shift_bit1)
(define-fun let47 () (_ BitVec 1) ((_ extract 1 1) let6))
(define-fun let48 () Bool (= let47 let3))
(define-fun let49 () Int (ite let48 let2 let1))
(define-fun let50 () Bool (= (mod (- let49 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let51 () Int fresh_pf2_shift_bit0)
(define-fun let52 () (_ BitVec 1) ((_ extract 0 0) let6))
(define-fun let53 () Bool (= let52 let3))
(define-fun let54 () Int (ite let53 let2 let1))
(define-fun let55 () Bool (= (mod (- let54 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let56 () Bool (and let55 let50 let45 let40 let35 let30 let25 let20 let15 let10))
(define-fun let57 () Int 512)
(define-fun let58 () (_ BitVec 1) ((_ extract 9 9) let5))
(define-fun let59 () Bool (= let58 let3))
(define-fun let60 () Int (ite let59 let57 let1))
(define-fun let61 () Int 256)
(define-fun let62 () (_ BitVec 1) ((_ extract 8 8) let5))
(define-fun let63 () Bool (= let62 let3))
(define-fun let64 () Int (ite let63 let61 let1))
(define-fun let65 () Int 128)
(define-fun let66 () (_ BitVec 1) ((_ extract 7 7) let5))
(define-fun let67 () Bool (= let66 let3))
(define-fun let68 () Int (ite let67 let65 let1))
(define-fun let69 () Int 64)
(define-fun let70 () (_ BitVec 1) ((_ extract 6 6) let5))
(define-fun let71 () Bool (= let70 let3))
(define-fun let72 () Int (ite let71 let69 let1))
(define-fun let73 () Int 32)
(define-fun let74 () (_ BitVec 1) ((_ extract 5 5) let5))
(define-fun let75 () Bool (= let74 let3))
(define-fun let76 () Int (ite let75 let73 let1))
(define-fun let77 () Int 16)
(define-fun let78 () (_ BitVec 1) ((_ extract 4 4) let5))
(define-fun let79 () Bool (= let78 let3))
(define-fun let80 () Int (ite let79 let77 let1))
(define-fun let81 () Int 8)
(define-fun let82 () (_ BitVec 1) ((_ extract 3 3) let5))
(define-fun let83 () Bool (= let82 let3))
(define-fun let84 () Int (ite let83 let81 let1))
(define-fun let85 () Int 4)
(define-fun let86 () (_ BitVec 1) ((_ extract 2 2) let5))
(define-fun let87 () Bool (= let86 let3))
(define-fun let88 () Int (ite let87 let85 let1))
(define-fun let89 () Int 2)
(define-fun let90 () (_ BitVec 1) ((_ extract 1 1) let5))
(define-fun let91 () Bool (= let90 let3))
(define-fun let92 () Int (ite let91 let89 let1))
(define-fun let93 () (_ BitVec 1) ((_ extract 0 0) let5))
(define-fun let94 () Bool (= let93 let3))
(define-fun let95 () Int (ite let94 let2 let1))
(define-fun let96 () Int (+ let95 let92 let88 let84 let80 let76 let72 let68 let64 let60))
(define-fun let97 () Int (- let96))
(define-fun let98 () Int (* let96 let89))
(define-fun let99 () Int (+ let98 let97))
(define-fun let100 () (_ BitVec 1) ((_ extract 0 0) let4))
(define-fun let101 () Bool (= let100 let3))
(define-fun let102 () Int (ite let101 let2 let1))
(define-fun let103 () Int (* let102 let99))
(define-fun let104 () Int (+ let103 let96))
(define-fun let105 () Int (- let104))
(define-fun let106 () Int (* let104 let85))
(define-fun let107 () Int (+ let106 let105))
(define-fun let108 () (_ BitVec 1) ((_ extract 1 1) let4))
(define-fun let109 () Bool (= let108 let3))
(define-fun let110 () Int (ite let109 let2 let1))
(define-fun let111 () Int (* let110 let107))
(define-fun let112 () Int (+ let111 let104))
(define-fun let113 () Int (- let112))
(define-fun let114 () Int (* let112 let77))
(define-fun let115 () Int (+ let114 let113))
(define-fun let116 () (_ BitVec 1) ((_ extract 2 2) let4))
(define-fun let117 () Bool (= let116 let3))
(define-fun let118 () Int (ite let117 let2 let1))
(define-fun let119 () Int (* let118 let115))
(define-fun let120 () Int (+ let119 let112))
(define-fun let121 () Int (- let120))
(define-fun let122 () Int (* let120 let61))
(define-fun let123 () Int (+ let122 let121))
(define-fun let124 () (_ BitVec 1) ((_ extract 3 3) let4))
(define-fun let125 () Bool (= let124 let3))
(define-fun let126 () Int (ite let125 let2 let1))
(define-fun let127 () Int (* let126 let123))
(define-fun let128 () Int (+ let127 let120))
(define-fun let129 () Int (- let128))
(define-fun let130 () Int fresh_pf1_is_zero)
(define-fun let131 () Int (- let130))
(define-fun let132 () Int (+ let131 let2))
(define-fun let133 () Int (* let132 let129))
(define-fun let134 () Int (+ let133 let128))
(define-fun let135 () Int 16777216)
(define-fun let136 () Int fresh_pf26_shift_bit24)
(define-fun let137 () Int (* let136 let135))
(define-fun let138 () Int 8388608)
(define-fun let139 () Int fresh_pf25_shift_bit23)
(define-fun let140 () Int (* let139 let138))
(define-fun let141 () Int 4194304)
(define-fun let142 () Int fresh_pf24_shift_bit22)
(define-fun let143 () Int (* let142 let141))
(define-fun let144 () Int 2097152)
(define-fun let145 () Int fresh_pf23_shift_bit21)
(define-fun let146 () Int (* let145 let144))
(define-fun let147 () Int 1048576)
(define-fun let148 () Int fresh_pf22_shift_bit20)
(define-fun let149 () Int (* let148 let147))
(define-fun let150 () Int 524288)
(define-fun let151 () Int fresh_pf21_shift_bit19)
(define-fun let152 () Int (* let151 let150))
(define-fun let153 () Int 262144)
(define-fun let154 () Int fresh_pf20_shift_bit18)
(define-fun let155 () Int (* let154 let153))
(define-fun let156 () Int 131072)
(define-fun let157 () Int fresh_pf19_shift_bit17)
(define-fun let158 () Int (* let157 let156))
(define-fun let159 () Int 65536)
(define-fun let160 () Int fresh_pf18_shift_bit16)
(define-fun let161 () Int (* let160 let159))
(define-fun let162 () Int 32768)
(define-fun let163 () Int fresh_pf17_shift_bit15)
(define-fun let164 () Int (* let163 let162))
(define-fun let165 () Int 16384)
(define-fun let166 () Int fresh_pf16_shift_bit14)
(define-fun let167 () Int (* let166 let165))
(define-fun let168 () Int 8192)
(define-fun let169 () Int fresh_pf15_shift_bit13)
(define-fun let170 () Int (* let169 let168))
(define-fun let171 () Int 4096)
(define-fun let172 () Int fresh_pf14_shift_bit12)
(define-fun let173 () Int (* let172 let171))
(define-fun let174 () Int 2048)
(define-fun let175 () Int fresh_pf13_shift_bit11)
(define-fun let176 () Int (* let175 let174))
(define-fun let177 () Int 1024)
(define-fun let178 () Int fresh_pf12_shift_bit10)
(define-fun let179 () Int (* let178 let177))
(define-fun let180 () Int (* let0 let57))
(define-fun let181 () Int (* let11 let61))
(define-fun let182 () Int (* let16 let65))
(define-fun let183 () Int (* let21 let69))
(define-fun let184 () Int (* let26 let73))
(define-fun let185 () Int (* let31 let77))
(define-fun let186 () Int (* let36 let81))
(define-fun let187 () Int (* let41 let85))
(define-fun let188 () Int (* let46 let89))
(define-fun let189 () Int (+ let51 let188 let187 let186 let185 let184 let183 let182 let181 let180 let179 let176 let173 let170 let167 let164 let161 let158 let155 let152 let149 let146 let143 let140 let137))
(define-fun let190 () Bool (= (mod (- let189 let134) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let191 () Int (* let136 let136))
(define-fun let192 () Bool (= (mod (- let191 let136) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let193 () Int (* let139 let139))
(define-fun let194 () Bool (= (mod (- let193 let139) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let195 () Int (* let142 let142))
(define-fun let196 () Bool (= (mod (- let195 let142) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let197 () Int (* let145 let145))
(define-fun let198 () Bool (= (mod (- let197 let145) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let199 () Int (* let148 let148))
(define-fun let200 () Bool (= (mod (- let199 let148) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let201 () Int (* let151 let151))
(define-fun let202 () Bool (= (mod (- let201 let151) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let203 () Int (* let154 let154))
(define-fun let204 () Bool (= (mod (- let203 let154) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let205 () Int (* let157 let157))
(define-fun let206 () Bool (= (mod (- let205 let157) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let207 () Int (* let160 let160))
(define-fun let208 () Bool (= (mod (- let207 let160) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let209 () Int (* let163 let163))
(define-fun let210 () Bool (= (mod (- let209 let163) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let211 () Int (* let166 let166))
(define-fun let212 () Bool (= (mod (- let211 let166) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let213 () Int (* let169 let169))
(define-fun let214 () Bool (= (mod (- let213 let169) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let215 () Int (* let172 let172))
(define-fun let216 () Bool (= (mod (- let215 let172) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let217 () Int (* let175 let175))
(define-fun let218 () Bool (= (mod (- let217 let175) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let219 () Int (* let178 let178))
(define-fun let220 () Bool (= (mod (- let219 let178) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let221 () Int (* let0 let0))
(define-fun let222 () Bool (= (mod (- let221 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let223 () Int (* let11 let11))
(define-fun let224 () Bool (= (mod (- let223 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let225 () Int (* let16 let16))
(define-fun let226 () Bool (= (mod (- let225 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let227 () Int (* let21 let21))
(define-fun let228 () Bool (= (mod (- let227 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let229 () Int (* let26 let26))
(define-fun let230 () Bool (= (mod (- let229 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let231 () Int (* let31 let31))
(define-fun let232 () Bool (= (mod (- let231 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let233 () Int (* let36 let36))
(define-fun let234 () Bool (= (mod (- let233 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let235 () Int (* let41 let41))
(define-fun let236 () Bool (= (mod (- let235 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let237 () Int (* let46 let46))
(define-fun let238 () Bool (= (mod (- let237 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let239 () Int (* let51 let51))
(define-fun let240 () Bool (= (mod (- let239 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let241 () (_ BitVec 1) ((_ extract 9 9) let4))
(define-fun let242 () Bool (= let241 let3))
(define-fun let243 () Int (ite let242 let2 let1))
(define-fun let244 () (_ BitVec 1) ((_ extract 8 8) let4))
(define-fun let245 () Bool (= let244 let3))
(define-fun let246 () Int (ite let245 let2 let1))
(define-fun let247 () (_ BitVec 1) ((_ extract 7 7) let4))
(define-fun let248 () Bool (= let247 let3))
(define-fun let249 () Int (ite let248 let2 let1))
(define-fun let250 () (_ BitVec 1) ((_ extract 6 6) let4))
(define-fun let251 () Bool (= let250 let3))
(define-fun let252 () Int (ite let251 let2 let1))
(define-fun let253 () (_ BitVec 1) ((_ extract 5 5) let4))
(define-fun let254 () Bool (= let253 let3))
(define-fun let255 () Int (ite let254 let2 let1))
(define-fun let256 () (_ BitVec 1) ((_ extract 4 4) let4))
(define-fun let257 () Bool (= let256 let3))
(define-fun let258 () Int (ite let257 let2 let1))
(define-fun let259 () Int (+ let258 let255 let252 let249 let246 let243))
(define-fun let260 () Int (* let130 let259))
(define-fun let261 () Bool (= (mod (- let260 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let262 () Int fresh_pf0_is_zero_inv)
(define-fun let263 () Int (* let262 let259))
(define-fun let264 () Bool (= (mod (- let263 let132) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let265 () Bool (and let264 let261 let240 let238 let236 let234 let232 let230 let228 let226 let224 let222 let220 let218 let216 let214 let212 let210 let208 let206 let204 let202 let200 let198 let196 let194 let192 let190))
(define-fun let266 () Bool (=> let265 let56))
(define-fun let267 () Bool (not let266))
(define-fun let262!p () (Poly Int) (PConst fresh_pf0_is_zero_inv))
(define-fun let2!p () (Poly Int) (PConst 1))
(define-fun let1!p () (Poly Int) (PConst 0))
(define-fun let258!p () (Poly Int) (PAdd (PMul (PConst sel_1) let2!p) (PMul (PSub (PConst 1) (PConst sel_1)) let1!p)))
(define-fun let255!p () (Poly Int) (PAdd (PMul (PConst sel_2) let2!p) (PMul (PSub (PConst 1) (PConst sel_2)) let1!p)))
(define-fun let252!p () (Poly Int) (PAdd (PMul (PConst sel_3) let2!p) (PMul (PSub (PConst 1) (PConst sel_3)) let1!p)))
(define-fun let249!p () (Poly Int) (PAdd (PMul (PConst sel_4) let2!p) (PMul (PSub (PConst 1) (PConst sel_4)) let1!p)))
(define-fun let246!p () (Poly Int) (PAdd (PMul (PConst sel_5) let2!p) (PMul (PSub (PConst 1) (PConst sel_5)) let1!p)))
(define-fun let243!p () (Poly Int) (PAdd (PMul (PConst sel_6) let2!p) (PMul (PSub (PConst 1) (PConst sel_6)) let1!p)))
(define-fun let259!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let258!p let255!p) let252!p) let249!p) let246!p) let243!p))
(define-fun let263!p () (Poly Int) (PMul let262!p let259!p))
(define-fun let130!p () (Poly Int) (PConst fresh_pf1_is_zero))
(define-fun let131!p () (Poly Int) (PNeg let130!p))
(define-fun let132!p () (Poly Int) (PAdd let131!p let2!p))
(define-fun let260!p () (Poly Int) (PMul let130!p let259!p))
(define-fun let51!p () (Poly Int) (PConst fresh_pf2_shift_bit0))
(define-fun let239!p () (Poly Int) (PMul let51!p let51!p))
(define-fun let46!p () (Poly Int) (PConst fresh_pf3_shift_bit1))
(define-fun let237!p () (Poly Int) (PMul let46!p let46!p))
(define-fun let41!p () (Poly Int) (PConst fresh_pf4_shift_bit2))
(define-fun let235!p () (Poly Int) (PMul let41!p let41!p))
(define-fun let36!p () (Poly Int) (PConst fresh_pf5_shift_bit3))
(define-fun let233!p () (Poly Int) (PMul let36!p let36!p))
(define-fun let31!p () (Poly Int) (PConst fresh_pf6_shift_bit4))
(define-fun let231!p () (Poly Int) (PMul let31!p let31!p))
(define-fun let26!p () (Poly Int) (PConst fresh_pf7_shift_bit5))
(define-fun let229!p () (Poly Int) (PMul let26!p let26!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf8_shift_bit6))
(define-fun let227!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf9_shift_bit7))
(define-fun let225!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let11!p () (Poly Int) (PConst fresh_pf10_shift_bit8))
(define-fun let223!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf11_shift_bit9))
(define-fun let221!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let178!p () (Poly Int) (PConst fresh_pf12_shift_bit10))
(define-fun let219!p () (Poly Int) (PMul let178!p let178!p))
(define-fun let175!p () (Poly Int) (PConst fresh_pf13_shift_bit11))
(define-fun let217!p () (Poly Int) (PMul let175!p let175!p))
(define-fun let172!p () (Poly Int) (PConst fresh_pf14_shift_bit12))
(define-fun let215!p () (Poly Int) (PMul let172!p let172!p))
(define-fun let169!p () (Poly Int) (PConst fresh_pf15_shift_bit13))
(define-fun let213!p () (Poly Int) (PMul let169!p let169!p))
(define-fun let166!p () (Poly Int) (PConst fresh_pf16_shift_bit14))
(define-fun let211!p () (Poly Int) (PMul let166!p let166!p))
(define-fun let163!p () (Poly Int) (PConst fresh_pf17_shift_bit15))
(define-fun let209!p () (Poly Int) (PMul let163!p let163!p))
(define-fun let160!p () (Poly Int) (PConst fresh_pf18_shift_bit16))
(define-fun let207!p () (Poly Int) (PMul let160!p let160!p))
(define-fun let157!p () (Poly Int) (PConst fresh_pf19_shift_bit17))
(define-fun let205!p () (Poly Int) (PMul let157!p let157!p))
(define-fun let154!p () (Poly Int) (PConst fresh_pf20_shift_bit18))
(define-fun let203!p () (Poly Int) (PMul let154!p let154!p))
(define-fun let151!p () (Poly Int) (PConst fresh_pf21_shift_bit19))
(define-fun let201!p () (Poly Int) (PMul let151!p let151!p))
(define-fun let148!p () (Poly Int) (PConst fresh_pf22_shift_bit20))
(define-fun let199!p () (Poly Int) (PMul let148!p let148!p))
(define-fun let145!p () (Poly Int) (PConst fresh_pf23_shift_bit21))
(define-fun let197!p () (Poly Int) (PMul let145!p let145!p))
(define-fun let142!p () (Poly Int) (PConst fresh_pf24_shift_bit22))
(define-fun let195!p () (Poly Int) (PMul let142!p let142!p))
(define-fun let139!p () (Poly Int) (PConst fresh_pf25_shift_bit23))
(define-fun let193!p () (Poly Int) (PMul let139!p let139!p))
(define-fun let136!p () (Poly Int) (PConst fresh_pf26_shift_bit24))
(define-fun let191!p () (Poly Int) (PMul let136!p let136!p))
(define-fun let89!p () (Poly Int) (PConst 2))
(define-fun let188!p () (Poly Int) (PMul let46!p let89!p))
(define-fun let85!p () (Poly Int) (PConst 4))
(define-fun let187!p () (Poly Int) (PMul let41!p let85!p))
(define-fun let81!p () (Poly Int) (PConst 8))
(define-fun let186!p () (Poly Int) (PMul let36!p let81!p))
(define-fun let77!p () (Poly Int) (PConst 16))
(define-fun let185!p () (Poly Int) (PMul let31!p let77!p))
(define-fun let73!p () (Poly Int) (PConst 32))
(define-fun let184!p () (Poly Int) (PMul let26!p let73!p))
(define-fun let69!p () (Poly Int) (PConst 64))
(define-fun let183!p () (Poly Int) (PMul let21!p let69!p))
(define-fun let65!p () (Poly Int) (PConst 128))
(define-fun let182!p () (Poly Int) (PMul let16!p let65!p))
(define-fun let61!p () (Poly Int) (PConst 256))
(define-fun let181!p () (Poly Int) (PMul let11!p let61!p))
(define-fun let57!p () (Poly Int) (PConst 512))
(define-fun let180!p () (Poly Int) (PMul let0!p let57!p))
(define-fun let177!p () (Poly Int) (PConst 1024))
(define-fun let179!p () (Poly Int) (PMul let178!p let177!p))
(define-fun let174!p () (Poly Int) (PConst 2048))
(define-fun let176!p () (Poly Int) (PMul let175!p let174!p))
(define-fun let171!p () (Poly Int) (PConst 4096))
(define-fun let173!p () (Poly Int) (PMul let172!p let171!p))
(define-fun let168!p () (Poly Int) (PConst 8192))
(define-fun let170!p () (Poly Int) (PMul let169!p let168!p))
(define-fun let165!p () (Poly Int) (PConst 16384))
(define-fun let167!p () (Poly Int) (PMul let166!p let165!p))
(define-fun let162!p () (Poly Int) (PConst 32768))
(define-fun let164!p () (Poly Int) (PMul let163!p let162!p))
(define-fun let159!p () (Poly Int) (PConst 65536))
(define-fun let161!p () (Poly Int) (PMul let160!p let159!p))
(define-fun let156!p () (Poly Int) (PConst 131072))
(define-fun let158!p () (Poly Int) (PMul let157!p let156!p))
(define-fun let153!p () (Poly Int) (PConst 262144))
(define-fun let155!p () (Poly Int) (PMul let154!p let153!p))
(define-fun let150!p () (Poly Int) (PConst 524288))
(define-fun let152!p () (Poly Int) (PMul let151!p let150!p))
(define-fun let147!p () (Poly Int) (PConst 1048576))
(define-fun let149!p () (Poly Int) (PMul let148!p let147!p))
(define-fun let144!p () (Poly Int) (PConst 2097152))
(define-fun let146!p () (Poly Int) (PMul let145!p let144!p))
(define-fun let141!p () (Poly Int) (PConst 4194304))
(define-fun let143!p () (Poly Int) (PMul let142!p let141!p))
(define-fun let138!p () (Poly Int) (PConst 8388608))
(define-fun let140!p () (Poly Int) (PMul let139!p let138!p))
(define-fun let135!p () (Poly Int) (PConst 16777216))
(define-fun let137!p () (Poly Int) (PMul let136!p let135!p))
(define-fun let189!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let51!p let188!p) let187!p) let186!p) let185!p) let184!p) let183!p) let182!p) let181!p) let180!p) let179!p) let176!p) let173!p) let170!p) let167!p) let164!p) let161!p) let158!p) let155!p) let152!p) let149!p) let146!p) let143!p) let140!p) let137!p))
(define-fun let126!p () (Poly Int) (PAdd (PMul (PConst sel_7) let2!p) (PMul (PSub (PConst 1) (PConst sel_7)) let1!p)))
(define-fun let118!p () (Poly Int) (PAdd (PMul (PConst sel_8) let2!p) (PMul (PSub (PConst 1) (PConst sel_8)) let1!p)))
(define-fun let110!p () (Poly Int) (PAdd (PMul (PConst sel_9) let2!p) (PMul (PSub (PConst 1) (PConst sel_9)) let1!p)))
(define-fun let102!p () (Poly Int) (PAdd (PMul (PConst sel_10) let2!p) (PMul (PSub (PConst 1) (PConst sel_10)) let1!p)))
(define-fun let95!p () (Poly Int) (PAdd (PMul (PConst sel_11) let2!p) (PMul (PSub (PConst 1) (PConst sel_11)) let1!p)))
(define-fun let92!p () (Poly Int) (PAdd (PMul (PConst sel_12) let89!p) (PMul (PSub (PConst 1) (PConst sel_12)) let1!p)))
(define-fun let88!p () (Poly Int) (PAdd (PMul (PConst sel_13) let85!p) (PMul (PSub (PConst 1) (PConst sel_13)) let1!p)))
(define-fun let84!p () (Poly Int) (PAdd (PMul (PConst sel_14) let81!p) (PMul (PSub (PConst 1) (PConst sel_14)) let1!p)))
(define-fun let80!p () (Poly Int) (PAdd (PMul (PConst sel_15) let77!p) (PMul (PSub (PConst 1) (PConst sel_15)) let1!p)))
(define-fun let76!p () (Poly Int) (PAdd (PMul (PConst sel_16) let73!p) (PMul (PSub (PConst 1) (PConst sel_16)) let1!p)))
(define-fun let72!p () (Poly Int) (PAdd (PMul (PConst sel_17) let69!p) (PMul (PSub (PConst 1) (PConst sel_17)) let1!p)))
(define-fun let68!p () (Poly Int) (PAdd (PMul (PConst sel_18) let65!p) (PMul (PSub (PConst 1) (PConst sel_18)) let1!p)))
(define-fun let64!p () (Poly Int) (PAdd (PMul (PConst sel_19) let61!p) (PMul (PSub (PConst 1) (PConst sel_19)) let1!p)))
(define-fun let60!p () (Poly Int) (PAdd (PMul (PConst sel_20) let57!p) (PMul (PSub (PConst 1) (PConst sel_20)) let1!p)))
(define-fun let96!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let95!p let92!p) let88!p) let84!p) let80!p) let76!p) let72!p) let68!p) let64!p) let60!p))
(define-fun let98!p () (Poly Int) (PMul let96!p let89!p))
(define-fun let97!p () (Poly Int) (PNeg let96!p))
(define-fun let99!p () (Poly Int) (PAdd let98!p let97!p))
(define-fun let103!p () (Poly Int) (PMul let102!p let99!p))
(define-fun let104!p () (Poly Int) (PAdd let103!p let96!p))
(define-fun let106!p () (Poly Int) (PMul let104!p let85!p))
(define-fun let105!p () (Poly Int) (PNeg let104!p))
(define-fun let107!p () (Poly Int) (PAdd let106!p let105!p))
(define-fun let111!p () (Poly Int) (PMul let110!p let107!p))
(define-fun let112!p () (Poly Int) (PAdd let111!p let104!p))
(define-fun let114!p () (Poly Int) (PMul let112!p let77!p))
(define-fun let113!p () (Poly Int) (PNeg let112!p))
(define-fun let115!p () (Poly Int) (PAdd let114!p let113!p))
(define-fun let119!p () (Poly Int) (PMul let118!p let115!p))
(define-fun let120!p () (Poly Int) (PAdd let119!p let112!p))
(define-fun let122!p () (Poly Int) (PMul let120!p let61!p))
(define-fun let121!p () (Poly Int) (PNeg let120!p))
(define-fun let123!p () (Poly Int) (PAdd let122!p let121!p))
(define-fun let127!p () (Poly Int) (PMul let126!p let123!p))
(define-fun let128!p () (Poly Int) (PAdd let127!p let120!p))
(define-fun let129!p () (Poly Int) (PNeg let128!p))
(define-fun let133!p () (Poly Int) (PMul let132!p let129!p))
(define-fun let134!p () (Poly Int) (PAdd let133!p let128!p))
; native part
(assert (>= fresh_pf11_shift_bit9 0)) ; native 0
(assert (< fresh_pf11_shift_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf10_shift_bit8 0)) ; native 2
(assert (< fresh_pf10_shift_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf9_shift_bit7 0)) ; native 4
(assert (< fresh_pf9_shift_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf8_shift_bit6 0)) ; native 6
(assert (< fresh_pf8_shift_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf7_shift_bit5 0)) ; native 8
(assert (< fresh_pf7_shift_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf6_shift_bit4 0)) ; native 10
(assert (< fresh_pf6_shift_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf5_shift_bit3 0)) ; native 12
(assert (< fresh_pf5_shift_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf4_shift_bit2 0)) ; native 14
(assert (< fresh_pf4_shift_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf3_shift_bit1 0)) ; native 16
(assert (< fresh_pf3_shift_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf2_shift_bit0 0)) ; native 18
(assert (< fresh_pf2_shift_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf1_is_zero 0)) ; native 20
(assert (< fresh_pf1_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf26_shift_bit24 0)) ; native 22
(assert (< fresh_pf26_shift_bit24 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf25_shift_bit23 0)) ; native 24
(assert (< fresh_pf25_shift_bit23 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf24_shift_bit22 0)) ; native 26
(assert (< fresh_pf24_shift_bit22 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf23_shift_bit21 0)) ; native 28
(assert (< fresh_pf23_shift_bit21 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf22_shift_bit20 0)) ; native 30
(assert (< fresh_pf22_shift_bit20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf21_shift_bit19 0)) ; native 32
(assert (< fresh_pf21_shift_bit19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf20_shift_bit18 0)) ; native 34
(assert (< fresh_pf20_shift_bit18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf19_shift_bit17 0)) ; native 36
(assert (< fresh_pf19_shift_bit17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf18_shift_bit16 0)) ; native 38
(assert (< fresh_pf18_shift_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= fresh_pf17_shift_bit15 0)) ; native 40
(assert (< fresh_pf17_shift_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= fresh_pf16_shift_bit14 0)) ; native 42
(assert (< fresh_pf16_shift_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= fresh_pf15_shift_bit13 0)) ; native 44
(assert (< fresh_pf15_shift_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= fresh_pf14_shift_bit12 0)) ; native 46
(assert (< fresh_pf14_shift_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= fresh_pf13_shift_bit11 0)) ; native 48
(assert (< fresh_pf13_shift_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= fresh_pf12_shift_bit10 0)) ; native 50
(assert (< fresh_pf12_shift_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= fresh_pf0_is_zero_inv 0)) ; native 52
(assert (< fresh_pf0_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert let264) ; native 54
(assert let261) ; native 55
(assert let240) ; native 56
(assert let238) ; native 57
(assert let236) ; native 58
(assert let234) ; native 59
(assert let232) ; native 60
(assert let230) ; native 61
(assert let228) ; native 62
(assert let226) ; native 63
(assert let224) ; native 64
(assert let222) ; native 65
(assert let220) ; native 66
(assert let218) ; native 67
(assert let216) ; native 68
(assert let214) ; native 69
(assert let212) ; native 70
(assert let210) ; native 71
(assert let208) ; native 72
(assert let206) ; native 73
(assert let204) ; native 74
(assert let202) ; native 75
(assert let200) ; native 76
(assert let198) ; native 77
(assert let196) ; native 78
(assert let194) ; native 79
(assert let192) ; native 80
(assert let190) ; native 81
(assert (not let56)) ; native 82
; selector definitions
(assert (= sel_1 (ite let257 1 0))) ; def sel_1
(assert (= sel_2 (ite let254 1 0))) ; def sel_2
(assert (= sel_3 (ite let251 1 0))) ; def sel_3
(assert (= sel_4 (ite let248 1 0))) ; def sel_4
(assert (= sel_5 (ite let245 1 0))) ; def sel_5
(assert (= sel_6 (ite let242 1 0))) ; def sel_6
(assert (= sel_7 (ite let125 1 0))) ; def sel_7
(assert (= sel_8 (ite let117 1 0))) ; def sel_8
(assert (= sel_9 (ite let109 1 0))) ; def sel_9
(assert (= sel_10 (ite let101 1 0))) ; def sel_10
(assert (= sel_11 (ite let94 1 0))) ; def sel_11
(assert (= sel_12 (ite let91 1 0))) ; def sel_12
(assert (= sel_13 (ite let87 1 0))) ; def sel_13
(assert (= sel_14 (ite let83 1 0))) ; def sel_14
(assert (= sel_15 (ite let79 1 0))) ; def sel_15
(assert (= sel_16 (ite let75 1 0))) ; def sel_16
(assert (= sel_17 (ite let71 1 0))) ; def sel_17
(assert (= sel_18 (ite let67 1 0))) ; def sel_18
(assert (= sel_19 (ite let63 1 0))) ; def sel_19
(assert (= sel_20 (ite let59 1 0))) ; def sel_20
; algebraic part
(assert (eqmodP1 let263!p let132!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 54
(assert (eqmodP1 let260!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 55
(assert (eqmodP1 let239!p let51!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 56
(assert (eqmodP1 let237!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 57
(assert (eqmodP1 let235!p let41!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 58
(assert (eqmodP1 let233!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 59
(assert (eqmodP1 let231!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 60
(assert (eqmodP1 let229!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 61
(assert (eqmodP1 let227!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 62
(assert (eqmodP1 let225!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 63
(assert (eqmodP1 let223!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 64
(assert (eqmodP1 let221!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 65
(assert (eqmodP1 let219!p let178!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 66
(assert (eqmodP1 let217!p let175!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 67
(assert (eqmodP1 let215!p let172!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 68
(assert (eqmodP1 let213!p let169!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 69
(assert (eqmodP1 let211!p let166!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 70
(assert (eqmodP1 let209!p let163!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 71
(assert (eqmodP1 let207!p let160!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 72
(assert (eqmodP1 let205!p let157!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 73
(assert (eqmodP1 let203!p let154!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 74
(assert (eqmodP1 let201!p let151!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 75
(assert (eqmodP1 let199!p let148!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 76
(assert (eqmodP1 let197!p let145!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 77
(assert (eqmodP1 let195!p let142!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 78
(assert (eqmodP1 let193!p let139!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 79
(assert (eqmodP1 let191!p let136!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 80
(assert (eqmodP1 let189!p let134!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 81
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
(check-sat)
(exit)
