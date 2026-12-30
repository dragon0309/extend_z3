; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvadd_18.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 20/20/20/20 disj 0/0/0/0 neg 1/0/1/0 other 38/0/38/0; selectors 36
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
(declare-fun fresh_pf17_sum_bit17 () Int)
(declare-fun b () (_ BitVec 18))
(declare-fun a () (_ BitVec 18))
(declare-fun fresh_pf16_sum_bit16 () Int)
(declare-fun fresh_pf15_sum_bit15 () Int)
(declare-fun fresh_pf14_sum_bit14 () Int)
(declare-fun fresh_pf13_sum_bit13 () Int)
(declare-fun fresh_pf12_sum_bit12 () Int)
(declare-fun fresh_pf11_sum_bit11 () Int)
(declare-fun fresh_pf10_sum_bit10 () Int)
(declare-fun fresh_pf9_sum_bit9 () Int)
(declare-fun fresh_pf8_sum_bit8 () Int)
(declare-fun fresh_pf7_sum_bit7 () Int)
(declare-fun fresh_pf6_sum_bit6 () Int)
(declare-fun fresh_pf5_sum_bit5 () Int)
(declare-fun fresh_pf4_sum_bit4 () Int)
(declare-fun fresh_pf3_sum_bit3 () Int)
(declare-fun fresh_pf2_sum_bit2 () Int)
(declare-fun fresh_pf1_sum_bit1 () Int)
(declare-fun fresh_pf0_sum_bit0 () Int)
(declare-fun fresh_pf18_sum_bit18 () Int)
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
(define-fun let0 () Int fresh_pf17_sum_bit17)
(define-fun let1 () Int 0)
(define-fun let2 () Int 1)
(define-fun let3 () (_ BitVec 1) #b1)
(define-fun let4 () (_ BitVec 18) b)
(define-fun let5 () (_ BitVec 18) a)
(define-fun let6 () (_ BitVec 18) (bvadd let5 let4))
(define-fun let7 () (_ BitVec 1) ((_ extract 17 17) let6))
(define-fun let8 () Bool (= let7 let3))
(define-fun let9 () Int (ite let8 let2 let1))
(define-fun let10 () Bool (= (mod (- let9 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let11 () Int fresh_pf16_sum_bit16)
(define-fun let12 () (_ BitVec 1) ((_ extract 16 16) let6))
(define-fun let13 () Bool (= let12 let3))
(define-fun let14 () Int (ite let13 let2 let1))
(define-fun let15 () Bool (= (mod (- let14 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Int fresh_pf15_sum_bit15)
(define-fun let17 () (_ BitVec 1) ((_ extract 15 15) let6))
(define-fun let18 () Bool (= let17 let3))
(define-fun let19 () Int (ite let18 let2 let1))
(define-fun let20 () Bool (= (mod (- let19 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int fresh_pf14_sum_bit14)
(define-fun let22 () (_ BitVec 1) ((_ extract 14 14) let6))
(define-fun let23 () Bool (= let22 let3))
(define-fun let24 () Int (ite let23 let2 let1))
(define-fun let25 () Bool (= (mod (- let24 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Int fresh_pf13_sum_bit13)
(define-fun let27 () (_ BitVec 1) ((_ extract 13 13) let6))
(define-fun let28 () Bool (= let27 let3))
(define-fun let29 () Int (ite let28 let2 let1))
(define-fun let30 () Bool (= (mod (- let29 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Int fresh_pf12_sum_bit12)
(define-fun let32 () (_ BitVec 1) ((_ extract 12 12) let6))
(define-fun let33 () Bool (= let32 let3))
(define-fun let34 () Int (ite let33 let2 let1))
(define-fun let35 () Bool (= (mod (- let34 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let36 () Int fresh_pf11_sum_bit11)
(define-fun let37 () (_ BitVec 1) ((_ extract 11 11) let6))
(define-fun let38 () Bool (= let37 let3))
(define-fun let39 () Int (ite let38 let2 let1))
(define-fun let40 () Bool (= (mod (- let39 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Int fresh_pf10_sum_bit10)
(define-fun let42 () (_ BitVec 1) ((_ extract 10 10) let6))
(define-fun let43 () Bool (= let42 let3))
(define-fun let44 () Int (ite let43 let2 let1))
(define-fun let45 () Bool (= (mod (- let44 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Int fresh_pf9_sum_bit9)
(define-fun let47 () (_ BitVec 1) ((_ extract 9 9) let6))
(define-fun let48 () Bool (= let47 let3))
(define-fun let49 () Int (ite let48 let2 let1))
(define-fun let50 () Bool (= (mod (- let49 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let51 () Int fresh_pf8_sum_bit8)
(define-fun let52 () (_ BitVec 1) ((_ extract 8 8) let6))
(define-fun let53 () Bool (= let52 let3))
(define-fun let54 () Int (ite let53 let2 let1))
(define-fun let55 () Bool (= (mod (- let54 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let56 () Int fresh_pf7_sum_bit7)
(define-fun let57 () (_ BitVec 1) ((_ extract 7 7) let6))
(define-fun let58 () Bool (= let57 let3))
(define-fun let59 () Int (ite let58 let2 let1))
(define-fun let60 () Bool (= (mod (- let59 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let61 () Int fresh_pf6_sum_bit6)
(define-fun let62 () (_ BitVec 1) ((_ extract 6 6) let6))
(define-fun let63 () Bool (= let62 let3))
(define-fun let64 () Int (ite let63 let2 let1))
(define-fun let65 () Bool (= (mod (- let64 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let66 () Int fresh_pf5_sum_bit5)
(define-fun let67 () (_ BitVec 1) ((_ extract 5 5) let6))
(define-fun let68 () Bool (= let67 let3))
(define-fun let69 () Int (ite let68 let2 let1))
(define-fun let70 () Bool (= (mod (- let69 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let71 () Int fresh_pf4_sum_bit4)
(define-fun let72 () (_ BitVec 1) ((_ extract 4 4) let6))
(define-fun let73 () Bool (= let72 let3))
(define-fun let74 () Int (ite let73 let2 let1))
(define-fun let75 () Bool (= (mod (- let74 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let76 () Int fresh_pf3_sum_bit3)
(define-fun let77 () (_ BitVec 1) ((_ extract 3 3) let6))
(define-fun let78 () Bool (= let77 let3))
(define-fun let79 () Int (ite let78 let2 let1))
(define-fun let80 () Bool (= (mod (- let79 let76) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let81 () Int fresh_pf2_sum_bit2)
(define-fun let82 () (_ BitVec 1) ((_ extract 2 2) let6))
(define-fun let83 () Bool (= let82 let3))
(define-fun let84 () Int (ite let83 let2 let1))
(define-fun let85 () Bool (= (mod (- let84 let81) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let86 () Int fresh_pf1_sum_bit1)
(define-fun let87 () (_ BitVec 1) ((_ extract 1 1) let6))
(define-fun let88 () Bool (= let87 let3))
(define-fun let89 () Int (ite let88 let2 let1))
(define-fun let90 () Bool (= (mod (- let89 let86) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let91 () Int fresh_pf0_sum_bit0)
(define-fun let92 () (_ BitVec 1) ((_ extract 0 0) let6))
(define-fun let93 () Bool (= let92 let3))
(define-fun let94 () Int (ite let93 let2 let1))
(define-fun let95 () Bool (= (mod (- let94 let91) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let96 () Bool (and let95 let90 let85 let80 let75 let70 let65 let60 let55 let50 let45 let40 let35 let30 let25 let20 let15 let10))
(define-fun let97 () Int 131072)
(define-fun let98 () (_ BitVec 1) ((_ extract 17 17) let4))
(define-fun let99 () Bool (= let98 let3))
(define-fun let100 () Int (ite let99 let97 let1))
(define-fun let101 () Int 65536)
(define-fun let102 () (_ BitVec 1) ((_ extract 16 16) let4))
(define-fun let103 () Bool (= let102 let3))
(define-fun let104 () Int (ite let103 let101 let1))
(define-fun let105 () Int 32768)
(define-fun let106 () (_ BitVec 1) ((_ extract 15 15) let4))
(define-fun let107 () Bool (= let106 let3))
(define-fun let108 () Int (ite let107 let105 let1))
(define-fun let109 () Int 16384)
(define-fun let110 () (_ BitVec 1) ((_ extract 14 14) let4))
(define-fun let111 () Bool (= let110 let3))
(define-fun let112 () Int (ite let111 let109 let1))
(define-fun let113 () Int 8192)
(define-fun let114 () (_ BitVec 1) ((_ extract 13 13) let4))
(define-fun let115 () Bool (= let114 let3))
(define-fun let116 () Int (ite let115 let113 let1))
(define-fun let117 () Int 4096)
(define-fun let118 () (_ BitVec 1) ((_ extract 12 12) let4))
(define-fun let119 () Bool (= let118 let3))
(define-fun let120 () Int (ite let119 let117 let1))
(define-fun let121 () Int 2048)
(define-fun let122 () (_ BitVec 1) ((_ extract 11 11) let4))
(define-fun let123 () Bool (= let122 let3))
(define-fun let124 () Int (ite let123 let121 let1))
(define-fun let125 () Int 1024)
(define-fun let126 () (_ BitVec 1) ((_ extract 10 10) let4))
(define-fun let127 () Bool (= let126 let3))
(define-fun let128 () Int (ite let127 let125 let1))
(define-fun let129 () Int 512)
(define-fun let130 () (_ BitVec 1) ((_ extract 9 9) let4))
(define-fun let131 () Bool (= let130 let3))
(define-fun let132 () Int (ite let131 let129 let1))
(define-fun let133 () Int 256)
(define-fun let134 () (_ BitVec 1) ((_ extract 8 8) let4))
(define-fun let135 () Bool (= let134 let3))
(define-fun let136 () Int (ite let135 let133 let1))
(define-fun let137 () Int 128)
(define-fun let138 () (_ BitVec 1) ((_ extract 7 7) let4))
(define-fun let139 () Bool (= let138 let3))
(define-fun let140 () Int (ite let139 let137 let1))
(define-fun let141 () Int 64)
(define-fun let142 () (_ BitVec 1) ((_ extract 6 6) let4))
(define-fun let143 () Bool (= let142 let3))
(define-fun let144 () Int (ite let143 let141 let1))
(define-fun let145 () Int 32)
(define-fun let146 () (_ BitVec 1) ((_ extract 5 5) let4))
(define-fun let147 () Bool (= let146 let3))
(define-fun let148 () Int (ite let147 let145 let1))
(define-fun let149 () Int 16)
(define-fun let150 () (_ BitVec 1) ((_ extract 4 4) let4))
(define-fun let151 () Bool (= let150 let3))
(define-fun let152 () Int (ite let151 let149 let1))
(define-fun let153 () Int 8)
(define-fun let154 () (_ BitVec 1) ((_ extract 3 3) let4))
(define-fun let155 () Bool (= let154 let3))
(define-fun let156 () Int (ite let155 let153 let1))
(define-fun let157 () Int 4)
(define-fun let158 () (_ BitVec 1) ((_ extract 2 2) let4))
(define-fun let159 () Bool (= let158 let3))
(define-fun let160 () Int (ite let159 let157 let1))
(define-fun let161 () Int 2)
(define-fun let162 () (_ BitVec 1) ((_ extract 1 1) let4))
(define-fun let163 () Bool (= let162 let3))
(define-fun let164 () Int (ite let163 let161 let1))
(define-fun let165 () (_ BitVec 1) ((_ extract 0 0) let4))
(define-fun let166 () Bool (= let165 let3))
(define-fun let167 () Int (ite let166 let2 let1))
(define-fun let168 () Int (+ let167 let164 let160 let156 let152 let148 let144 let140 let136 let132 let128 let124 let120 let116 let112 let108 let104 let100))
(define-fun let169 () (_ BitVec 1) ((_ extract 17 17) let5))
(define-fun let170 () Bool (= let169 let3))
(define-fun let171 () Int (ite let170 let97 let1))
(define-fun let172 () (_ BitVec 1) ((_ extract 16 16) let5))
(define-fun let173 () Bool (= let172 let3))
(define-fun let174 () Int (ite let173 let101 let1))
(define-fun let175 () (_ BitVec 1) ((_ extract 15 15) let5))
(define-fun let176 () Bool (= let175 let3))
(define-fun let177 () Int (ite let176 let105 let1))
(define-fun let178 () (_ BitVec 1) ((_ extract 14 14) let5))
(define-fun let179 () Bool (= let178 let3))
(define-fun let180 () Int (ite let179 let109 let1))
(define-fun let181 () (_ BitVec 1) ((_ extract 13 13) let5))
(define-fun let182 () Bool (= let181 let3))
(define-fun let183 () Int (ite let182 let113 let1))
(define-fun let184 () (_ BitVec 1) ((_ extract 12 12) let5))
(define-fun let185 () Bool (= let184 let3))
(define-fun let186 () Int (ite let185 let117 let1))
(define-fun let187 () (_ BitVec 1) ((_ extract 11 11) let5))
(define-fun let188 () Bool (= let187 let3))
(define-fun let189 () Int (ite let188 let121 let1))
(define-fun let190 () (_ BitVec 1) ((_ extract 10 10) let5))
(define-fun let191 () Bool (= let190 let3))
(define-fun let192 () Int (ite let191 let125 let1))
(define-fun let193 () (_ BitVec 1) ((_ extract 9 9) let5))
(define-fun let194 () Bool (= let193 let3))
(define-fun let195 () Int (ite let194 let129 let1))
(define-fun let196 () (_ BitVec 1) ((_ extract 8 8) let5))
(define-fun let197 () Bool (= let196 let3))
(define-fun let198 () Int (ite let197 let133 let1))
(define-fun let199 () (_ BitVec 1) ((_ extract 7 7) let5))
(define-fun let200 () Bool (= let199 let3))
(define-fun let201 () Int (ite let200 let137 let1))
(define-fun let202 () (_ BitVec 1) ((_ extract 6 6) let5))
(define-fun let203 () Bool (= let202 let3))
(define-fun let204 () Int (ite let203 let141 let1))
(define-fun let205 () (_ BitVec 1) ((_ extract 5 5) let5))
(define-fun let206 () Bool (= let205 let3))
(define-fun let207 () Int (ite let206 let145 let1))
(define-fun let208 () (_ BitVec 1) ((_ extract 4 4) let5))
(define-fun let209 () Bool (= let208 let3))
(define-fun let210 () Int (ite let209 let149 let1))
(define-fun let211 () (_ BitVec 1) ((_ extract 3 3) let5))
(define-fun let212 () Bool (= let211 let3))
(define-fun let213 () Int (ite let212 let153 let1))
(define-fun let214 () (_ BitVec 1) ((_ extract 2 2) let5))
(define-fun let215 () Bool (= let214 let3))
(define-fun let216 () Int (ite let215 let157 let1))
(define-fun let217 () (_ BitVec 1) ((_ extract 1 1) let5))
(define-fun let218 () Bool (= let217 let3))
(define-fun let219 () Int (ite let218 let161 let1))
(define-fun let220 () (_ BitVec 1) ((_ extract 0 0) let5))
(define-fun let221 () Bool (= let220 let3))
(define-fun let222 () Int (ite let221 let2 let1))
(define-fun let223 () Int (+ let222 let219 let216 let213 let210 let207 let204 let201 let198 let195 let192 let189 let186 let183 let180 let177 let174 let171))
(define-fun let224 () Int (+ let223 let168))
(define-fun let225 () Int 262144)
(define-fun let226 () Int fresh_pf18_sum_bit18)
(define-fun let227 () Int (* let226 let225))
(define-fun let228 () Int (* let0 let97))
(define-fun let229 () Int (* let11 let101))
(define-fun let230 () Int (* let16 let105))
(define-fun let231 () Int (* let21 let109))
(define-fun let232 () Int (* let26 let113))
(define-fun let233 () Int (* let31 let117))
(define-fun let234 () Int (* let36 let121))
(define-fun let235 () Int (* let41 let125))
(define-fun let236 () Int (* let46 let129))
(define-fun let237 () Int (* let51 let133))
(define-fun let238 () Int (* let56 let137))
(define-fun let239 () Int (* let61 let141))
(define-fun let240 () Int (* let66 let145))
(define-fun let241 () Int (* let71 let149))
(define-fun let242 () Int (* let76 let153))
(define-fun let243 () Int (* let81 let157))
(define-fun let244 () Int (* let86 let161))
(define-fun let245 () Int (+ let91 let244 let243 let242 let241 let240 let239 let238 let237 let236 let235 let234 let233 let232 let231 let230 let229 let228 let227))
(define-fun let246 () Bool (= (mod (- let245 let224) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let247 () Int (* let226 let226))
(define-fun let248 () Bool (= (mod (- let247 let226) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let249 () Int (* let0 let0))
(define-fun let250 () Bool (= (mod (- let249 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let251 () Int (* let11 let11))
(define-fun let252 () Bool (= (mod (- let251 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let253 () Int (* let16 let16))
(define-fun let254 () Bool (= (mod (- let253 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let255 () Int (* let21 let21))
(define-fun let256 () Bool (= (mod (- let255 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let257 () Int (* let26 let26))
(define-fun let258 () Bool (= (mod (- let257 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let259 () Int (* let31 let31))
(define-fun let260 () Bool (= (mod (- let259 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let261 () Int (* let36 let36))
(define-fun let262 () Bool (= (mod (- let261 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let263 () Int (* let41 let41))
(define-fun let264 () Bool (= (mod (- let263 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let265 () Int (* let46 let46))
(define-fun let266 () Bool (= (mod (- let265 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let267 () Int (* let51 let51))
(define-fun let268 () Bool (= (mod (- let267 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let269 () Int (* let56 let56))
(define-fun let270 () Bool (= (mod (- let269 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let271 () Int (* let61 let61))
(define-fun let272 () Bool (= (mod (- let271 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let273 () Int (* let66 let66))
(define-fun let274 () Bool (= (mod (- let273 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let275 () Int (* let71 let71))
(define-fun let276 () Bool (= (mod (- let275 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let277 () Int (* let76 let76))
(define-fun let278 () Bool (= (mod (- let277 let76) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let279 () Int (* let81 let81))
(define-fun let280 () Bool (= (mod (- let279 let81) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let281 () Int (* let86 let86))
(define-fun let282 () Bool (= (mod (- let281 let86) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let283 () Int (* let91 let91))
(define-fun let284 () Bool (= (mod (- let283 let91) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let285 () Bool (and let284 let282 let280 let278 let276 let274 let272 let270 let268 let266 let264 let262 let260 let258 let256 let254 let252 let250 let248 let246))
(define-fun let286 () Bool (=> let285 let96))
(define-fun let287 () Bool (not let286))
(define-fun let91!p () (Poly Int) (PConst fresh_pf0_sum_bit0))
(define-fun let283!p () (Poly Int) (PMul let91!p let91!p))
(define-fun let86!p () (Poly Int) (PConst fresh_pf1_sum_bit1))
(define-fun let281!p () (Poly Int) (PMul let86!p let86!p))
(define-fun let81!p () (Poly Int) (PConst fresh_pf2_sum_bit2))
(define-fun let279!p () (Poly Int) (PMul let81!p let81!p))
(define-fun let76!p () (Poly Int) (PConst fresh_pf3_sum_bit3))
(define-fun let277!p () (Poly Int) (PMul let76!p let76!p))
(define-fun let71!p () (Poly Int) (PConst fresh_pf4_sum_bit4))
(define-fun let275!p () (Poly Int) (PMul let71!p let71!p))
(define-fun let66!p () (Poly Int) (PConst fresh_pf5_sum_bit5))
(define-fun let273!p () (Poly Int) (PMul let66!p let66!p))
(define-fun let61!p () (Poly Int) (PConst fresh_pf6_sum_bit6))
(define-fun let271!p () (Poly Int) (PMul let61!p let61!p))
(define-fun let56!p () (Poly Int) (PConst fresh_pf7_sum_bit7))
(define-fun let269!p () (Poly Int) (PMul let56!p let56!p))
(define-fun let51!p () (Poly Int) (PConst fresh_pf8_sum_bit8))
(define-fun let267!p () (Poly Int) (PMul let51!p let51!p))
(define-fun let46!p () (Poly Int) (PConst fresh_pf9_sum_bit9))
(define-fun let265!p () (Poly Int) (PMul let46!p let46!p))
(define-fun let41!p () (Poly Int) (PConst fresh_pf10_sum_bit10))
(define-fun let263!p () (Poly Int) (PMul let41!p let41!p))
(define-fun let36!p () (Poly Int) (PConst fresh_pf11_sum_bit11))
(define-fun let261!p () (Poly Int) (PMul let36!p let36!p))
(define-fun let31!p () (Poly Int) (PConst fresh_pf12_sum_bit12))
(define-fun let259!p () (Poly Int) (PMul let31!p let31!p))
(define-fun let26!p () (Poly Int) (PConst fresh_pf13_sum_bit13))
(define-fun let257!p () (Poly Int) (PMul let26!p let26!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf14_sum_bit14))
(define-fun let255!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf15_sum_bit15))
(define-fun let253!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let11!p () (Poly Int) (PConst fresh_pf16_sum_bit16))
(define-fun let251!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf17_sum_bit17))
(define-fun let249!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let226!p () (Poly Int) (PConst fresh_pf18_sum_bit18))
(define-fun let247!p () (Poly Int) (PMul let226!p let226!p))
(define-fun let161!p () (Poly Int) (PConst 2))
(define-fun let244!p () (Poly Int) (PMul let86!p let161!p))
(define-fun let157!p () (Poly Int) (PConst 4))
(define-fun let243!p () (Poly Int) (PMul let81!p let157!p))
(define-fun let153!p () (Poly Int) (PConst 8))
(define-fun let242!p () (Poly Int) (PMul let76!p let153!p))
(define-fun let149!p () (Poly Int) (PConst 16))
(define-fun let241!p () (Poly Int) (PMul let71!p let149!p))
(define-fun let145!p () (Poly Int) (PConst 32))
(define-fun let240!p () (Poly Int) (PMul let66!p let145!p))
(define-fun let141!p () (Poly Int) (PConst 64))
(define-fun let239!p () (Poly Int) (PMul let61!p let141!p))
(define-fun let137!p () (Poly Int) (PConst 128))
(define-fun let238!p () (Poly Int) (PMul let56!p let137!p))
(define-fun let133!p () (Poly Int) (PConst 256))
(define-fun let237!p () (Poly Int) (PMul let51!p let133!p))
(define-fun let129!p () (Poly Int) (PConst 512))
(define-fun let236!p () (Poly Int) (PMul let46!p let129!p))
(define-fun let125!p () (Poly Int) (PConst 1024))
(define-fun let235!p () (Poly Int) (PMul let41!p let125!p))
(define-fun let121!p () (Poly Int) (PConst 2048))
(define-fun let234!p () (Poly Int) (PMul let36!p let121!p))
(define-fun let117!p () (Poly Int) (PConst 4096))
(define-fun let233!p () (Poly Int) (PMul let31!p let117!p))
(define-fun let113!p () (Poly Int) (PConst 8192))
(define-fun let232!p () (Poly Int) (PMul let26!p let113!p))
(define-fun let109!p () (Poly Int) (PConst 16384))
(define-fun let231!p () (Poly Int) (PMul let21!p let109!p))
(define-fun let105!p () (Poly Int) (PConst 32768))
(define-fun let230!p () (Poly Int) (PMul let16!p let105!p))
(define-fun let101!p () (Poly Int) (PConst 65536))
(define-fun let229!p () (Poly Int) (PMul let11!p let101!p))
(define-fun let97!p () (Poly Int) (PConst 131072))
(define-fun let228!p () (Poly Int) (PMul let0!p let97!p))
(define-fun let225!p () (Poly Int) (PConst 262144))
(define-fun let227!p () (Poly Int) (PMul let226!p let225!p))
(define-fun let245!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let91!p let244!p) let243!p) let242!p) let241!p) let240!p) let239!p) let238!p) let237!p) let236!p) let235!p) let234!p) let233!p) let232!p) let231!p) let230!p) let229!p) let228!p) let227!p))
(define-fun let2!p () (Poly Int) (PConst 1))
(define-fun let1!p () (Poly Int) (PConst 0))
(define-fun let222!p () (Poly Int) (PAdd (PMul (PConst sel_1) let2!p) (PMul (PSub (PConst 1) (PConst sel_1)) let1!p)))
(define-fun let219!p () (Poly Int) (PAdd (PMul (PConst sel_2) let161!p) (PMul (PSub (PConst 1) (PConst sel_2)) let1!p)))
(define-fun let216!p () (Poly Int) (PAdd (PMul (PConst sel_3) let157!p) (PMul (PSub (PConst 1) (PConst sel_3)) let1!p)))
(define-fun let213!p () (Poly Int) (PAdd (PMul (PConst sel_4) let153!p) (PMul (PSub (PConst 1) (PConst sel_4)) let1!p)))
(define-fun let210!p () (Poly Int) (PAdd (PMul (PConst sel_5) let149!p) (PMul (PSub (PConst 1) (PConst sel_5)) let1!p)))
(define-fun let207!p () (Poly Int) (PAdd (PMul (PConst sel_6) let145!p) (PMul (PSub (PConst 1) (PConst sel_6)) let1!p)))
(define-fun let204!p () (Poly Int) (PAdd (PMul (PConst sel_7) let141!p) (PMul (PSub (PConst 1) (PConst sel_7)) let1!p)))
(define-fun let201!p () (Poly Int) (PAdd (PMul (PConst sel_8) let137!p) (PMul (PSub (PConst 1) (PConst sel_8)) let1!p)))
(define-fun let198!p () (Poly Int) (PAdd (PMul (PConst sel_9) let133!p) (PMul (PSub (PConst 1) (PConst sel_9)) let1!p)))
(define-fun let195!p () (Poly Int) (PAdd (PMul (PConst sel_10) let129!p) (PMul (PSub (PConst 1) (PConst sel_10)) let1!p)))
(define-fun let192!p () (Poly Int) (PAdd (PMul (PConst sel_11) let125!p) (PMul (PSub (PConst 1) (PConst sel_11)) let1!p)))
(define-fun let189!p () (Poly Int) (PAdd (PMul (PConst sel_12) let121!p) (PMul (PSub (PConst 1) (PConst sel_12)) let1!p)))
(define-fun let186!p () (Poly Int) (PAdd (PMul (PConst sel_13) let117!p) (PMul (PSub (PConst 1) (PConst sel_13)) let1!p)))
(define-fun let183!p () (Poly Int) (PAdd (PMul (PConst sel_14) let113!p) (PMul (PSub (PConst 1) (PConst sel_14)) let1!p)))
(define-fun let180!p () (Poly Int) (PAdd (PMul (PConst sel_15) let109!p) (PMul (PSub (PConst 1) (PConst sel_15)) let1!p)))
(define-fun let177!p () (Poly Int) (PAdd (PMul (PConst sel_16) let105!p) (PMul (PSub (PConst 1) (PConst sel_16)) let1!p)))
(define-fun let174!p () (Poly Int) (PAdd (PMul (PConst sel_17) let101!p) (PMul (PSub (PConst 1) (PConst sel_17)) let1!p)))
(define-fun let171!p () (Poly Int) (PAdd (PMul (PConst sel_18) let97!p) (PMul (PSub (PConst 1) (PConst sel_18)) let1!p)))
(define-fun let223!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let222!p let219!p) let216!p) let213!p) let210!p) let207!p) let204!p) let201!p) let198!p) let195!p) let192!p) let189!p) let186!p) let183!p) let180!p) let177!p) let174!p) let171!p))
(define-fun let167!p () (Poly Int) (PAdd (PMul (PConst sel_19) let2!p) (PMul (PSub (PConst 1) (PConst sel_19)) let1!p)))
(define-fun let164!p () (Poly Int) (PAdd (PMul (PConst sel_20) let161!p) (PMul (PSub (PConst 1) (PConst sel_20)) let1!p)))
(define-fun let160!p () (Poly Int) (PAdd (PMul (PConst sel_21) let157!p) (PMul (PSub (PConst 1) (PConst sel_21)) let1!p)))
(define-fun let156!p () (Poly Int) (PAdd (PMul (PConst sel_22) let153!p) (PMul (PSub (PConst 1) (PConst sel_22)) let1!p)))
(define-fun let152!p () (Poly Int) (PAdd (PMul (PConst sel_23) let149!p) (PMul (PSub (PConst 1) (PConst sel_23)) let1!p)))
(define-fun let148!p () (Poly Int) (PAdd (PMul (PConst sel_24) let145!p) (PMul (PSub (PConst 1) (PConst sel_24)) let1!p)))
(define-fun let144!p () (Poly Int) (PAdd (PMul (PConst sel_25) let141!p) (PMul (PSub (PConst 1) (PConst sel_25)) let1!p)))
(define-fun let140!p () (Poly Int) (PAdd (PMul (PConst sel_26) let137!p) (PMul (PSub (PConst 1) (PConst sel_26)) let1!p)))
(define-fun let136!p () (Poly Int) (PAdd (PMul (PConst sel_27) let133!p) (PMul (PSub (PConst 1) (PConst sel_27)) let1!p)))
(define-fun let132!p () (Poly Int) (PAdd (PMul (PConst sel_28) let129!p) (PMul (PSub (PConst 1) (PConst sel_28)) let1!p)))
(define-fun let128!p () (Poly Int) (PAdd (PMul (PConst sel_29) let125!p) (PMul (PSub (PConst 1) (PConst sel_29)) let1!p)))
(define-fun let124!p () (Poly Int) (PAdd (PMul (PConst sel_30) let121!p) (PMul (PSub (PConst 1) (PConst sel_30)) let1!p)))
(define-fun let120!p () (Poly Int) (PAdd (PMul (PConst sel_31) let117!p) (PMul (PSub (PConst 1) (PConst sel_31)) let1!p)))
(define-fun let116!p () (Poly Int) (PAdd (PMul (PConst sel_32) let113!p) (PMul (PSub (PConst 1) (PConst sel_32)) let1!p)))
(define-fun let112!p () (Poly Int) (PAdd (PMul (PConst sel_33) let109!p) (PMul (PSub (PConst 1) (PConst sel_33)) let1!p)))
(define-fun let108!p () (Poly Int) (PAdd (PMul (PConst sel_34) let105!p) (PMul (PSub (PConst 1) (PConst sel_34)) let1!p)))
(define-fun let104!p () (Poly Int) (PAdd (PMul (PConst sel_35) let101!p) (PMul (PSub (PConst 1) (PConst sel_35)) let1!p)))
(define-fun let100!p () (Poly Int) (PAdd (PMul (PConst sel_36) let97!p) (PMul (PSub (PConst 1) (PConst sel_36)) let1!p)))
(define-fun let168!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let167!p let164!p) let160!p) let156!p) let152!p) let148!p) let144!p) let140!p) let136!p) let132!p) let128!p) let124!p) let120!p) let116!p) let112!p) let108!p) let104!p) let100!p))
(define-fun let224!p () (Poly Int) (PAdd let223!p let168!p))
; native part
(assert (>= fresh_pf17_sum_bit17 0)) ; native 0
(assert (< fresh_pf17_sum_bit17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf16_sum_bit16 0)) ; native 2
(assert (< fresh_pf16_sum_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf15_sum_bit15 0)) ; native 4
(assert (< fresh_pf15_sum_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf14_sum_bit14 0)) ; native 6
(assert (< fresh_pf14_sum_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf13_sum_bit13 0)) ; native 8
(assert (< fresh_pf13_sum_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf12_sum_bit12 0)) ; native 10
(assert (< fresh_pf12_sum_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf11_sum_bit11 0)) ; native 12
(assert (< fresh_pf11_sum_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf10_sum_bit10 0)) ; native 14
(assert (< fresh_pf10_sum_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf9_sum_bit9 0)) ; native 16
(assert (< fresh_pf9_sum_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf8_sum_bit8 0)) ; native 18
(assert (< fresh_pf8_sum_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf7_sum_bit7 0)) ; native 20
(assert (< fresh_pf7_sum_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf6_sum_bit6 0)) ; native 22
(assert (< fresh_pf6_sum_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf5_sum_bit5 0)) ; native 24
(assert (< fresh_pf5_sum_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf4_sum_bit4 0)) ; native 26
(assert (< fresh_pf4_sum_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf3_sum_bit3 0)) ; native 28
(assert (< fresh_pf3_sum_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf2_sum_bit2 0)) ; native 30
(assert (< fresh_pf2_sum_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf1_sum_bit1 0)) ; native 32
(assert (< fresh_pf1_sum_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf0_sum_bit0 0)) ; native 34
(assert (< fresh_pf0_sum_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf18_sum_bit18 0)) ; native 36
(assert (< fresh_pf18_sum_bit18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert let284) ; native 38
(assert let282) ; native 39
(assert let280) ; native 40
(assert let278) ; native 41
(assert let276) ; native 42
(assert let274) ; native 43
(assert let272) ; native 44
(assert let270) ; native 45
(assert let268) ; native 46
(assert let266) ; native 47
(assert let264) ; native 48
(assert let262) ; native 49
(assert let260) ; native 50
(assert let258) ; native 51
(assert let256) ; native 52
(assert let254) ; native 53
(assert let252) ; native 54
(assert let250) ; native 55
(assert let248) ; native 56
(assert let246) ; native 57
(assert (not let96)) ; native 58
; selector definitions
(assert (= sel_1 (ite let221 1 0))) ; def sel_1
(assert (= sel_2 (ite let218 1 0))) ; def sel_2
(assert (= sel_3 (ite let215 1 0))) ; def sel_3
(assert (= sel_4 (ite let212 1 0))) ; def sel_4
(assert (= sel_5 (ite let209 1 0))) ; def sel_5
(assert (= sel_6 (ite let206 1 0))) ; def sel_6
(assert (= sel_7 (ite let203 1 0))) ; def sel_7
(assert (= sel_8 (ite let200 1 0))) ; def sel_8
(assert (= sel_9 (ite let197 1 0))) ; def sel_9
(assert (= sel_10 (ite let194 1 0))) ; def sel_10
(assert (= sel_11 (ite let191 1 0))) ; def sel_11
(assert (= sel_12 (ite let188 1 0))) ; def sel_12
(assert (= sel_13 (ite let185 1 0))) ; def sel_13
(assert (= sel_14 (ite let182 1 0))) ; def sel_14
(assert (= sel_15 (ite let179 1 0))) ; def sel_15
(assert (= sel_16 (ite let176 1 0))) ; def sel_16
(assert (= sel_17 (ite let173 1 0))) ; def sel_17
(assert (= sel_18 (ite let170 1 0))) ; def sel_18
(assert (= sel_19 (ite let166 1 0))) ; def sel_19
(assert (= sel_20 (ite let163 1 0))) ; def sel_20
(assert (= sel_21 (ite let159 1 0))) ; def sel_21
(assert (= sel_22 (ite let155 1 0))) ; def sel_22
(assert (= sel_23 (ite let151 1 0))) ; def sel_23
(assert (= sel_24 (ite let147 1 0))) ; def sel_24
(assert (= sel_25 (ite let143 1 0))) ; def sel_25
(assert (= sel_26 (ite let139 1 0))) ; def sel_26
(assert (= sel_27 (ite let135 1 0))) ; def sel_27
(assert (= sel_28 (ite let131 1 0))) ; def sel_28
(assert (= sel_29 (ite let127 1 0))) ; def sel_29
(assert (= sel_30 (ite let123 1 0))) ; def sel_30
(assert (= sel_31 (ite let119 1 0))) ; def sel_31
(assert (= sel_32 (ite let115 1 0))) ; def sel_32
(assert (= sel_33 (ite let111 1 0))) ; def sel_33
(assert (= sel_34 (ite let107 1 0))) ; def sel_34
(assert (= sel_35 (ite let103 1 0))) ; def sel_35
(assert (= sel_36 (ite let99 1 0))) ; def sel_36
; algebraic part
(assert (eqmodP1 let283!p let91!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 38
(assert (eqmodP1 let281!p let86!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 39
(assert (eqmodP1 let279!p let81!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 40
(assert (eqmodP1 let277!p let76!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 41
(assert (eqmodP1 let275!p let71!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 42
(assert (eqmodP1 let273!p let66!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 43
(assert (eqmodP1 let271!p let61!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 44
(assert (eqmodP1 let269!p let56!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 45
(assert (eqmodP1 let267!p let51!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 46
(assert (eqmodP1 let265!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 47
(assert (eqmodP1 let263!p let41!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 48
(assert (eqmodP1 let261!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 49
(assert (eqmodP1 let259!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 50
(assert (eqmodP1 let257!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 51
(assert (eqmodP1 let255!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 52
(assert (eqmodP1 let253!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 53
(assert (eqmodP1 let251!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 54
(assert (eqmodP1 let249!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 55
(assert (eqmodP1 let247!p let226!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 56
(assert (eqmodP1 let245!p let224!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 57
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
