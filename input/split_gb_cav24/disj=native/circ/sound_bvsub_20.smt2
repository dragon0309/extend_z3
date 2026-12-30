; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvsub_20.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 22/22/22/22 disj 0/0/0/0 neg 1/0/1/0 other 42/0/42/0; selectors 40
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
(declare-fun fresh_pf19_sub_bit19 () Int)
(declare-fun b () (_ BitVec 20))
(declare-fun a () (_ BitVec 20))
(declare-fun fresh_pf18_sub_bit18 () Int)
(declare-fun fresh_pf17_sub_bit17 () Int)
(declare-fun fresh_pf16_sub_bit16 () Int)
(declare-fun fresh_pf15_sub_bit15 () Int)
(declare-fun fresh_pf14_sub_bit14 () Int)
(declare-fun fresh_pf13_sub_bit13 () Int)
(declare-fun fresh_pf12_sub_bit12 () Int)
(declare-fun fresh_pf11_sub_bit11 () Int)
(declare-fun fresh_pf10_sub_bit10 () Int)
(declare-fun fresh_pf9_sub_bit9 () Int)
(declare-fun fresh_pf8_sub_bit8 () Int)
(declare-fun fresh_pf7_sub_bit7 () Int)
(declare-fun fresh_pf6_sub_bit6 () Int)
(declare-fun fresh_pf5_sub_bit5 () Int)
(declare-fun fresh_pf4_sub_bit4 () Int)
(declare-fun fresh_pf3_sub_bit3 () Int)
(declare-fun fresh_pf2_sub_bit2 () Int)
(declare-fun fresh_pf1_sub_bit1 () Int)
(declare-fun fresh_pf0_sub_bit0 () Int)
(declare-fun fresh_pf20_sub_bit20 () Int)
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
(define-fun let0 () Int fresh_pf19_sub_bit19)
(define-fun let1 () Int 0)
(define-fun let2 () Int 1)
(define-fun let3 () (_ BitVec 1) #b1)
(define-fun let4 () (_ BitVec 20) b)
(define-fun let5 () (_ BitVec 20) a)
(define-fun let6 () (_ BitVec 20) (bvsub let5 let4))
(define-fun let7 () (_ BitVec 1) ((_ extract 19 19) let6))
(define-fun let8 () Bool (= let7 let3))
(define-fun let9 () Int (ite let8 let2 let1))
(define-fun let10 () Bool (= (mod (- let9 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let11 () Int fresh_pf18_sub_bit18)
(define-fun let12 () (_ BitVec 1) ((_ extract 18 18) let6))
(define-fun let13 () Bool (= let12 let3))
(define-fun let14 () Int (ite let13 let2 let1))
(define-fun let15 () Bool (= (mod (- let14 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Int fresh_pf17_sub_bit17)
(define-fun let17 () (_ BitVec 1) ((_ extract 17 17) let6))
(define-fun let18 () Bool (= let17 let3))
(define-fun let19 () Int (ite let18 let2 let1))
(define-fun let20 () Bool (= (mod (- let19 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int fresh_pf16_sub_bit16)
(define-fun let22 () (_ BitVec 1) ((_ extract 16 16) let6))
(define-fun let23 () Bool (= let22 let3))
(define-fun let24 () Int (ite let23 let2 let1))
(define-fun let25 () Bool (= (mod (- let24 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Int fresh_pf15_sub_bit15)
(define-fun let27 () (_ BitVec 1) ((_ extract 15 15) let6))
(define-fun let28 () Bool (= let27 let3))
(define-fun let29 () Int (ite let28 let2 let1))
(define-fun let30 () Bool (= (mod (- let29 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Int fresh_pf14_sub_bit14)
(define-fun let32 () (_ BitVec 1) ((_ extract 14 14) let6))
(define-fun let33 () Bool (= let32 let3))
(define-fun let34 () Int (ite let33 let2 let1))
(define-fun let35 () Bool (= (mod (- let34 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let36 () Int fresh_pf13_sub_bit13)
(define-fun let37 () (_ BitVec 1) ((_ extract 13 13) let6))
(define-fun let38 () Bool (= let37 let3))
(define-fun let39 () Int (ite let38 let2 let1))
(define-fun let40 () Bool (= (mod (- let39 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Int fresh_pf12_sub_bit12)
(define-fun let42 () (_ BitVec 1) ((_ extract 12 12) let6))
(define-fun let43 () Bool (= let42 let3))
(define-fun let44 () Int (ite let43 let2 let1))
(define-fun let45 () Bool (= (mod (- let44 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Int fresh_pf11_sub_bit11)
(define-fun let47 () (_ BitVec 1) ((_ extract 11 11) let6))
(define-fun let48 () Bool (= let47 let3))
(define-fun let49 () Int (ite let48 let2 let1))
(define-fun let50 () Bool (= (mod (- let49 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let51 () Int fresh_pf10_sub_bit10)
(define-fun let52 () (_ BitVec 1) ((_ extract 10 10) let6))
(define-fun let53 () Bool (= let52 let3))
(define-fun let54 () Int (ite let53 let2 let1))
(define-fun let55 () Bool (= (mod (- let54 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let56 () Int fresh_pf9_sub_bit9)
(define-fun let57 () (_ BitVec 1) ((_ extract 9 9) let6))
(define-fun let58 () Bool (= let57 let3))
(define-fun let59 () Int (ite let58 let2 let1))
(define-fun let60 () Bool (= (mod (- let59 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let61 () Int fresh_pf8_sub_bit8)
(define-fun let62 () (_ BitVec 1) ((_ extract 8 8) let6))
(define-fun let63 () Bool (= let62 let3))
(define-fun let64 () Int (ite let63 let2 let1))
(define-fun let65 () Bool (= (mod (- let64 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let66 () Int fresh_pf7_sub_bit7)
(define-fun let67 () (_ BitVec 1) ((_ extract 7 7) let6))
(define-fun let68 () Bool (= let67 let3))
(define-fun let69 () Int (ite let68 let2 let1))
(define-fun let70 () Bool (= (mod (- let69 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let71 () Int fresh_pf6_sub_bit6)
(define-fun let72 () (_ BitVec 1) ((_ extract 6 6) let6))
(define-fun let73 () Bool (= let72 let3))
(define-fun let74 () Int (ite let73 let2 let1))
(define-fun let75 () Bool (= (mod (- let74 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let76 () Int fresh_pf5_sub_bit5)
(define-fun let77 () (_ BitVec 1) ((_ extract 5 5) let6))
(define-fun let78 () Bool (= let77 let3))
(define-fun let79 () Int (ite let78 let2 let1))
(define-fun let80 () Bool (= (mod (- let79 let76) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let81 () Int fresh_pf4_sub_bit4)
(define-fun let82 () (_ BitVec 1) ((_ extract 4 4) let6))
(define-fun let83 () Bool (= let82 let3))
(define-fun let84 () Int (ite let83 let2 let1))
(define-fun let85 () Bool (= (mod (- let84 let81) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let86 () Int fresh_pf3_sub_bit3)
(define-fun let87 () (_ BitVec 1) ((_ extract 3 3) let6))
(define-fun let88 () Bool (= let87 let3))
(define-fun let89 () Int (ite let88 let2 let1))
(define-fun let90 () Bool (= (mod (- let89 let86) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let91 () Int fresh_pf2_sub_bit2)
(define-fun let92 () (_ BitVec 1) ((_ extract 2 2) let6))
(define-fun let93 () Bool (= let92 let3))
(define-fun let94 () Int (ite let93 let2 let1))
(define-fun let95 () Bool (= (mod (- let94 let91) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let96 () Int fresh_pf1_sub_bit1)
(define-fun let97 () (_ BitVec 1) ((_ extract 1 1) let6))
(define-fun let98 () Bool (= let97 let3))
(define-fun let99 () Int (ite let98 let2 let1))
(define-fun let100 () Bool (= (mod (- let99 let96) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let101 () Int fresh_pf0_sub_bit0)
(define-fun let102 () (_ BitVec 1) ((_ extract 0 0) let6))
(define-fun let103 () Bool (= let102 let3))
(define-fun let104 () Int (ite let103 let2 let1))
(define-fun let105 () Bool (= (mod (- let104 let101) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let106 () Bool (and let105 let100 let95 let90 let85 let80 let75 let70 let65 let60 let55 let50 let45 let40 let35 let30 let25 let20 let15 let10))
(define-fun let107 () Int 1048576)
(define-fun let108 () Int 524288)
(define-fun let109 () (_ BitVec 1) ((_ extract 19 19) let4))
(define-fun let110 () Bool (= let109 let3))
(define-fun let111 () Int (ite let110 let108 let1))
(define-fun let112 () Int 262144)
(define-fun let113 () (_ BitVec 1) ((_ extract 18 18) let4))
(define-fun let114 () Bool (= let113 let3))
(define-fun let115 () Int (ite let114 let112 let1))
(define-fun let116 () Int 131072)
(define-fun let117 () (_ BitVec 1) ((_ extract 17 17) let4))
(define-fun let118 () Bool (= let117 let3))
(define-fun let119 () Int (ite let118 let116 let1))
(define-fun let120 () Int 65536)
(define-fun let121 () (_ BitVec 1) ((_ extract 16 16) let4))
(define-fun let122 () Bool (= let121 let3))
(define-fun let123 () Int (ite let122 let120 let1))
(define-fun let124 () Int 32768)
(define-fun let125 () (_ BitVec 1) ((_ extract 15 15) let4))
(define-fun let126 () Bool (= let125 let3))
(define-fun let127 () Int (ite let126 let124 let1))
(define-fun let128 () Int 16384)
(define-fun let129 () (_ BitVec 1) ((_ extract 14 14) let4))
(define-fun let130 () Bool (= let129 let3))
(define-fun let131 () Int (ite let130 let128 let1))
(define-fun let132 () Int 8192)
(define-fun let133 () (_ BitVec 1) ((_ extract 13 13) let4))
(define-fun let134 () Bool (= let133 let3))
(define-fun let135 () Int (ite let134 let132 let1))
(define-fun let136 () Int 4096)
(define-fun let137 () (_ BitVec 1) ((_ extract 12 12) let4))
(define-fun let138 () Bool (= let137 let3))
(define-fun let139 () Int (ite let138 let136 let1))
(define-fun let140 () Int 2048)
(define-fun let141 () (_ BitVec 1) ((_ extract 11 11) let4))
(define-fun let142 () Bool (= let141 let3))
(define-fun let143 () Int (ite let142 let140 let1))
(define-fun let144 () Int 1024)
(define-fun let145 () (_ BitVec 1) ((_ extract 10 10) let4))
(define-fun let146 () Bool (= let145 let3))
(define-fun let147 () Int (ite let146 let144 let1))
(define-fun let148 () Int 512)
(define-fun let149 () (_ BitVec 1) ((_ extract 9 9) let4))
(define-fun let150 () Bool (= let149 let3))
(define-fun let151 () Int (ite let150 let148 let1))
(define-fun let152 () Int 256)
(define-fun let153 () (_ BitVec 1) ((_ extract 8 8) let4))
(define-fun let154 () Bool (= let153 let3))
(define-fun let155 () Int (ite let154 let152 let1))
(define-fun let156 () Int 128)
(define-fun let157 () (_ BitVec 1) ((_ extract 7 7) let4))
(define-fun let158 () Bool (= let157 let3))
(define-fun let159 () Int (ite let158 let156 let1))
(define-fun let160 () Int 64)
(define-fun let161 () (_ BitVec 1) ((_ extract 6 6) let4))
(define-fun let162 () Bool (= let161 let3))
(define-fun let163 () Int (ite let162 let160 let1))
(define-fun let164 () Int 32)
(define-fun let165 () (_ BitVec 1) ((_ extract 5 5) let4))
(define-fun let166 () Bool (= let165 let3))
(define-fun let167 () Int (ite let166 let164 let1))
(define-fun let168 () Int 16)
(define-fun let169 () (_ BitVec 1) ((_ extract 4 4) let4))
(define-fun let170 () Bool (= let169 let3))
(define-fun let171 () Int (ite let170 let168 let1))
(define-fun let172 () Int 8)
(define-fun let173 () (_ BitVec 1) ((_ extract 3 3) let4))
(define-fun let174 () Bool (= let173 let3))
(define-fun let175 () Int (ite let174 let172 let1))
(define-fun let176 () Int 4)
(define-fun let177 () (_ BitVec 1) ((_ extract 2 2) let4))
(define-fun let178 () Bool (= let177 let3))
(define-fun let179 () Int (ite let178 let176 let1))
(define-fun let180 () Int 2)
(define-fun let181 () (_ BitVec 1) ((_ extract 1 1) let4))
(define-fun let182 () Bool (= let181 let3))
(define-fun let183 () Int (ite let182 let180 let1))
(define-fun let184 () (_ BitVec 1) ((_ extract 0 0) let4))
(define-fun let185 () Bool (= let184 let3))
(define-fun let186 () Int (ite let185 let2 let1))
(define-fun let187 () Int (+ let186 let183 let179 let175 let171 let167 let163 let159 let155 let151 let147 let143 let139 let135 let131 let127 let123 let119 let115 let111))
(define-fun let188 () Int (- let187))
(define-fun let189 () (_ BitVec 1) ((_ extract 19 19) let5))
(define-fun let190 () Bool (= let189 let3))
(define-fun let191 () Int (ite let190 let108 let1))
(define-fun let192 () (_ BitVec 1) ((_ extract 18 18) let5))
(define-fun let193 () Bool (= let192 let3))
(define-fun let194 () Int (ite let193 let112 let1))
(define-fun let195 () (_ BitVec 1) ((_ extract 17 17) let5))
(define-fun let196 () Bool (= let195 let3))
(define-fun let197 () Int (ite let196 let116 let1))
(define-fun let198 () (_ BitVec 1) ((_ extract 16 16) let5))
(define-fun let199 () Bool (= let198 let3))
(define-fun let200 () Int (ite let199 let120 let1))
(define-fun let201 () (_ BitVec 1) ((_ extract 15 15) let5))
(define-fun let202 () Bool (= let201 let3))
(define-fun let203 () Int (ite let202 let124 let1))
(define-fun let204 () (_ BitVec 1) ((_ extract 14 14) let5))
(define-fun let205 () Bool (= let204 let3))
(define-fun let206 () Int (ite let205 let128 let1))
(define-fun let207 () (_ BitVec 1) ((_ extract 13 13) let5))
(define-fun let208 () Bool (= let207 let3))
(define-fun let209 () Int (ite let208 let132 let1))
(define-fun let210 () (_ BitVec 1) ((_ extract 12 12) let5))
(define-fun let211 () Bool (= let210 let3))
(define-fun let212 () Int (ite let211 let136 let1))
(define-fun let213 () (_ BitVec 1) ((_ extract 11 11) let5))
(define-fun let214 () Bool (= let213 let3))
(define-fun let215 () Int (ite let214 let140 let1))
(define-fun let216 () (_ BitVec 1) ((_ extract 10 10) let5))
(define-fun let217 () Bool (= let216 let3))
(define-fun let218 () Int (ite let217 let144 let1))
(define-fun let219 () (_ BitVec 1) ((_ extract 9 9) let5))
(define-fun let220 () Bool (= let219 let3))
(define-fun let221 () Int (ite let220 let148 let1))
(define-fun let222 () (_ BitVec 1) ((_ extract 8 8) let5))
(define-fun let223 () Bool (= let222 let3))
(define-fun let224 () Int (ite let223 let152 let1))
(define-fun let225 () (_ BitVec 1) ((_ extract 7 7) let5))
(define-fun let226 () Bool (= let225 let3))
(define-fun let227 () Int (ite let226 let156 let1))
(define-fun let228 () (_ BitVec 1) ((_ extract 6 6) let5))
(define-fun let229 () Bool (= let228 let3))
(define-fun let230 () Int (ite let229 let160 let1))
(define-fun let231 () (_ BitVec 1) ((_ extract 5 5) let5))
(define-fun let232 () Bool (= let231 let3))
(define-fun let233 () Int (ite let232 let164 let1))
(define-fun let234 () (_ BitVec 1) ((_ extract 4 4) let5))
(define-fun let235 () Bool (= let234 let3))
(define-fun let236 () Int (ite let235 let168 let1))
(define-fun let237 () (_ BitVec 1) ((_ extract 3 3) let5))
(define-fun let238 () Bool (= let237 let3))
(define-fun let239 () Int (ite let238 let172 let1))
(define-fun let240 () (_ BitVec 1) ((_ extract 2 2) let5))
(define-fun let241 () Bool (= let240 let3))
(define-fun let242 () Int (ite let241 let176 let1))
(define-fun let243 () (_ BitVec 1) ((_ extract 1 1) let5))
(define-fun let244 () Bool (= let243 let3))
(define-fun let245 () Int (ite let244 let180 let1))
(define-fun let246 () (_ BitVec 1) ((_ extract 0 0) let5))
(define-fun let247 () Bool (= let246 let3))
(define-fun let248 () Int (ite let247 let2 let1))
(define-fun let249 () Int (+ let248 let245 let242 let239 let236 let233 let230 let227 let224 let221 let218 let215 let212 let209 let206 let203 let200 let197 let194 let191))
(define-fun let250 () Int (+ let249 let188 let107))
(define-fun let251 () Int fresh_pf20_sub_bit20)
(define-fun let252 () Int (* let251 let107))
(define-fun let253 () Int (* let0 let108))
(define-fun let254 () Int (* let11 let112))
(define-fun let255 () Int (* let16 let116))
(define-fun let256 () Int (* let21 let120))
(define-fun let257 () Int (* let26 let124))
(define-fun let258 () Int (* let31 let128))
(define-fun let259 () Int (* let36 let132))
(define-fun let260 () Int (* let41 let136))
(define-fun let261 () Int (* let46 let140))
(define-fun let262 () Int (* let51 let144))
(define-fun let263 () Int (* let56 let148))
(define-fun let264 () Int (* let61 let152))
(define-fun let265 () Int (* let66 let156))
(define-fun let266 () Int (* let71 let160))
(define-fun let267 () Int (* let76 let164))
(define-fun let268 () Int (* let81 let168))
(define-fun let269 () Int (* let86 let172))
(define-fun let270 () Int (* let91 let176))
(define-fun let271 () Int (* let96 let180))
(define-fun let272 () Int (+ let101 let271 let270 let269 let268 let267 let266 let265 let264 let263 let262 let261 let260 let259 let258 let257 let256 let255 let254 let253 let252))
(define-fun let273 () Bool (= (mod (- let272 let250) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let274 () Int (* let251 let251))
(define-fun let275 () Bool (= (mod (- let274 let251) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let276 () Int (* let0 let0))
(define-fun let277 () Bool (= (mod (- let276 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let278 () Int (* let11 let11))
(define-fun let279 () Bool (= (mod (- let278 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let280 () Int (* let16 let16))
(define-fun let281 () Bool (= (mod (- let280 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let282 () Int (* let21 let21))
(define-fun let283 () Bool (= (mod (- let282 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let284 () Int (* let26 let26))
(define-fun let285 () Bool (= (mod (- let284 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let286 () Int (* let31 let31))
(define-fun let287 () Bool (= (mod (- let286 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let288 () Int (* let36 let36))
(define-fun let289 () Bool (= (mod (- let288 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let290 () Int (* let41 let41))
(define-fun let291 () Bool (= (mod (- let290 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let292 () Int (* let46 let46))
(define-fun let293 () Bool (= (mod (- let292 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let294 () Int (* let51 let51))
(define-fun let295 () Bool (= (mod (- let294 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let296 () Int (* let56 let56))
(define-fun let297 () Bool (= (mod (- let296 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let298 () Int (* let61 let61))
(define-fun let299 () Bool (= (mod (- let298 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let300 () Int (* let66 let66))
(define-fun let301 () Bool (= (mod (- let300 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let302 () Int (* let71 let71))
(define-fun let303 () Bool (= (mod (- let302 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let304 () Int (* let76 let76))
(define-fun let305 () Bool (= (mod (- let304 let76) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let306 () Int (* let81 let81))
(define-fun let307 () Bool (= (mod (- let306 let81) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let308 () Int (* let86 let86))
(define-fun let309 () Bool (= (mod (- let308 let86) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let310 () Int (* let91 let91))
(define-fun let311 () Bool (= (mod (- let310 let91) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let312 () Int (* let96 let96))
(define-fun let313 () Bool (= (mod (- let312 let96) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let314 () Int (* let101 let101))
(define-fun let315 () Bool (= (mod (- let314 let101) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let316 () Bool (and let315 let313 let311 let309 let307 let305 let303 let301 let299 let297 let295 let293 let291 let289 let287 let285 let283 let281 let279 let277 let275 let273))
(define-fun let317 () Bool (=> let316 let106))
(define-fun let318 () Bool (not let317))
(define-fun let101!p () (Poly Int) (PConst fresh_pf0_sub_bit0))
(define-fun let314!p () (Poly Int) (PMul let101!p let101!p))
(define-fun let96!p () (Poly Int) (PConst fresh_pf1_sub_bit1))
(define-fun let312!p () (Poly Int) (PMul let96!p let96!p))
(define-fun let91!p () (Poly Int) (PConst fresh_pf2_sub_bit2))
(define-fun let310!p () (Poly Int) (PMul let91!p let91!p))
(define-fun let86!p () (Poly Int) (PConst fresh_pf3_sub_bit3))
(define-fun let308!p () (Poly Int) (PMul let86!p let86!p))
(define-fun let81!p () (Poly Int) (PConst fresh_pf4_sub_bit4))
(define-fun let306!p () (Poly Int) (PMul let81!p let81!p))
(define-fun let76!p () (Poly Int) (PConst fresh_pf5_sub_bit5))
(define-fun let304!p () (Poly Int) (PMul let76!p let76!p))
(define-fun let71!p () (Poly Int) (PConst fresh_pf6_sub_bit6))
(define-fun let302!p () (Poly Int) (PMul let71!p let71!p))
(define-fun let66!p () (Poly Int) (PConst fresh_pf7_sub_bit7))
(define-fun let300!p () (Poly Int) (PMul let66!p let66!p))
(define-fun let61!p () (Poly Int) (PConst fresh_pf8_sub_bit8))
(define-fun let298!p () (Poly Int) (PMul let61!p let61!p))
(define-fun let56!p () (Poly Int) (PConst fresh_pf9_sub_bit9))
(define-fun let296!p () (Poly Int) (PMul let56!p let56!p))
(define-fun let51!p () (Poly Int) (PConst fresh_pf10_sub_bit10))
(define-fun let294!p () (Poly Int) (PMul let51!p let51!p))
(define-fun let46!p () (Poly Int) (PConst fresh_pf11_sub_bit11))
(define-fun let292!p () (Poly Int) (PMul let46!p let46!p))
(define-fun let41!p () (Poly Int) (PConst fresh_pf12_sub_bit12))
(define-fun let290!p () (Poly Int) (PMul let41!p let41!p))
(define-fun let36!p () (Poly Int) (PConst fresh_pf13_sub_bit13))
(define-fun let288!p () (Poly Int) (PMul let36!p let36!p))
(define-fun let31!p () (Poly Int) (PConst fresh_pf14_sub_bit14))
(define-fun let286!p () (Poly Int) (PMul let31!p let31!p))
(define-fun let26!p () (Poly Int) (PConst fresh_pf15_sub_bit15))
(define-fun let284!p () (Poly Int) (PMul let26!p let26!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf16_sub_bit16))
(define-fun let282!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf17_sub_bit17))
(define-fun let280!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let11!p () (Poly Int) (PConst fresh_pf18_sub_bit18))
(define-fun let278!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf19_sub_bit19))
(define-fun let276!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let251!p () (Poly Int) (PConst fresh_pf20_sub_bit20))
(define-fun let274!p () (Poly Int) (PMul let251!p let251!p))
(define-fun let180!p () (Poly Int) (PConst 2))
(define-fun let271!p () (Poly Int) (PMul let96!p let180!p))
(define-fun let176!p () (Poly Int) (PConst 4))
(define-fun let270!p () (Poly Int) (PMul let91!p let176!p))
(define-fun let172!p () (Poly Int) (PConst 8))
(define-fun let269!p () (Poly Int) (PMul let86!p let172!p))
(define-fun let168!p () (Poly Int) (PConst 16))
(define-fun let268!p () (Poly Int) (PMul let81!p let168!p))
(define-fun let164!p () (Poly Int) (PConst 32))
(define-fun let267!p () (Poly Int) (PMul let76!p let164!p))
(define-fun let160!p () (Poly Int) (PConst 64))
(define-fun let266!p () (Poly Int) (PMul let71!p let160!p))
(define-fun let156!p () (Poly Int) (PConst 128))
(define-fun let265!p () (Poly Int) (PMul let66!p let156!p))
(define-fun let152!p () (Poly Int) (PConst 256))
(define-fun let264!p () (Poly Int) (PMul let61!p let152!p))
(define-fun let148!p () (Poly Int) (PConst 512))
(define-fun let263!p () (Poly Int) (PMul let56!p let148!p))
(define-fun let144!p () (Poly Int) (PConst 1024))
(define-fun let262!p () (Poly Int) (PMul let51!p let144!p))
(define-fun let140!p () (Poly Int) (PConst 2048))
(define-fun let261!p () (Poly Int) (PMul let46!p let140!p))
(define-fun let136!p () (Poly Int) (PConst 4096))
(define-fun let260!p () (Poly Int) (PMul let41!p let136!p))
(define-fun let132!p () (Poly Int) (PConst 8192))
(define-fun let259!p () (Poly Int) (PMul let36!p let132!p))
(define-fun let128!p () (Poly Int) (PConst 16384))
(define-fun let258!p () (Poly Int) (PMul let31!p let128!p))
(define-fun let124!p () (Poly Int) (PConst 32768))
(define-fun let257!p () (Poly Int) (PMul let26!p let124!p))
(define-fun let120!p () (Poly Int) (PConst 65536))
(define-fun let256!p () (Poly Int) (PMul let21!p let120!p))
(define-fun let116!p () (Poly Int) (PConst 131072))
(define-fun let255!p () (Poly Int) (PMul let16!p let116!p))
(define-fun let112!p () (Poly Int) (PConst 262144))
(define-fun let254!p () (Poly Int) (PMul let11!p let112!p))
(define-fun let108!p () (Poly Int) (PConst 524288))
(define-fun let253!p () (Poly Int) (PMul let0!p let108!p))
(define-fun let107!p () (Poly Int) (PConst 1048576))
(define-fun let252!p () (Poly Int) (PMul let251!p let107!p))
(define-fun let272!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let101!p let271!p) let270!p) let269!p) let268!p) let267!p) let266!p) let265!p) let264!p) let263!p) let262!p) let261!p) let260!p) let259!p) let258!p) let257!p) let256!p) let255!p) let254!p) let253!p) let252!p))
(define-fun let2!p () (Poly Int) (PConst 1))
(define-fun let1!p () (Poly Int) (PConst 0))
(define-fun let248!p () (Poly Int) (PAdd (PMul (PConst sel_1) let2!p) (PMul (PSub (PConst 1) (PConst sel_1)) let1!p)))
(define-fun let245!p () (Poly Int) (PAdd (PMul (PConst sel_2) let180!p) (PMul (PSub (PConst 1) (PConst sel_2)) let1!p)))
(define-fun let242!p () (Poly Int) (PAdd (PMul (PConst sel_3) let176!p) (PMul (PSub (PConst 1) (PConst sel_3)) let1!p)))
(define-fun let239!p () (Poly Int) (PAdd (PMul (PConst sel_4) let172!p) (PMul (PSub (PConst 1) (PConst sel_4)) let1!p)))
(define-fun let236!p () (Poly Int) (PAdd (PMul (PConst sel_5) let168!p) (PMul (PSub (PConst 1) (PConst sel_5)) let1!p)))
(define-fun let233!p () (Poly Int) (PAdd (PMul (PConst sel_6) let164!p) (PMul (PSub (PConst 1) (PConst sel_6)) let1!p)))
(define-fun let230!p () (Poly Int) (PAdd (PMul (PConst sel_7) let160!p) (PMul (PSub (PConst 1) (PConst sel_7)) let1!p)))
(define-fun let227!p () (Poly Int) (PAdd (PMul (PConst sel_8) let156!p) (PMul (PSub (PConst 1) (PConst sel_8)) let1!p)))
(define-fun let224!p () (Poly Int) (PAdd (PMul (PConst sel_9) let152!p) (PMul (PSub (PConst 1) (PConst sel_9)) let1!p)))
(define-fun let221!p () (Poly Int) (PAdd (PMul (PConst sel_10) let148!p) (PMul (PSub (PConst 1) (PConst sel_10)) let1!p)))
(define-fun let218!p () (Poly Int) (PAdd (PMul (PConst sel_11) let144!p) (PMul (PSub (PConst 1) (PConst sel_11)) let1!p)))
(define-fun let215!p () (Poly Int) (PAdd (PMul (PConst sel_12) let140!p) (PMul (PSub (PConst 1) (PConst sel_12)) let1!p)))
(define-fun let212!p () (Poly Int) (PAdd (PMul (PConst sel_13) let136!p) (PMul (PSub (PConst 1) (PConst sel_13)) let1!p)))
(define-fun let209!p () (Poly Int) (PAdd (PMul (PConst sel_14) let132!p) (PMul (PSub (PConst 1) (PConst sel_14)) let1!p)))
(define-fun let206!p () (Poly Int) (PAdd (PMul (PConst sel_15) let128!p) (PMul (PSub (PConst 1) (PConst sel_15)) let1!p)))
(define-fun let203!p () (Poly Int) (PAdd (PMul (PConst sel_16) let124!p) (PMul (PSub (PConst 1) (PConst sel_16)) let1!p)))
(define-fun let200!p () (Poly Int) (PAdd (PMul (PConst sel_17) let120!p) (PMul (PSub (PConst 1) (PConst sel_17)) let1!p)))
(define-fun let197!p () (Poly Int) (PAdd (PMul (PConst sel_18) let116!p) (PMul (PSub (PConst 1) (PConst sel_18)) let1!p)))
(define-fun let194!p () (Poly Int) (PAdd (PMul (PConst sel_19) let112!p) (PMul (PSub (PConst 1) (PConst sel_19)) let1!p)))
(define-fun let191!p () (Poly Int) (PAdd (PMul (PConst sel_20) let108!p) (PMul (PSub (PConst 1) (PConst sel_20)) let1!p)))
(define-fun let249!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let248!p let245!p) let242!p) let239!p) let236!p) let233!p) let230!p) let227!p) let224!p) let221!p) let218!p) let215!p) let212!p) let209!p) let206!p) let203!p) let200!p) let197!p) let194!p) let191!p))
(define-fun let186!p () (Poly Int) (PAdd (PMul (PConst sel_21) let2!p) (PMul (PSub (PConst 1) (PConst sel_21)) let1!p)))
(define-fun let183!p () (Poly Int) (PAdd (PMul (PConst sel_22) let180!p) (PMul (PSub (PConst 1) (PConst sel_22)) let1!p)))
(define-fun let179!p () (Poly Int) (PAdd (PMul (PConst sel_23) let176!p) (PMul (PSub (PConst 1) (PConst sel_23)) let1!p)))
(define-fun let175!p () (Poly Int) (PAdd (PMul (PConst sel_24) let172!p) (PMul (PSub (PConst 1) (PConst sel_24)) let1!p)))
(define-fun let171!p () (Poly Int) (PAdd (PMul (PConst sel_25) let168!p) (PMul (PSub (PConst 1) (PConst sel_25)) let1!p)))
(define-fun let167!p () (Poly Int) (PAdd (PMul (PConst sel_26) let164!p) (PMul (PSub (PConst 1) (PConst sel_26)) let1!p)))
(define-fun let163!p () (Poly Int) (PAdd (PMul (PConst sel_27) let160!p) (PMul (PSub (PConst 1) (PConst sel_27)) let1!p)))
(define-fun let159!p () (Poly Int) (PAdd (PMul (PConst sel_28) let156!p) (PMul (PSub (PConst 1) (PConst sel_28)) let1!p)))
(define-fun let155!p () (Poly Int) (PAdd (PMul (PConst sel_29) let152!p) (PMul (PSub (PConst 1) (PConst sel_29)) let1!p)))
(define-fun let151!p () (Poly Int) (PAdd (PMul (PConst sel_30) let148!p) (PMul (PSub (PConst 1) (PConst sel_30)) let1!p)))
(define-fun let147!p () (Poly Int) (PAdd (PMul (PConst sel_31) let144!p) (PMul (PSub (PConst 1) (PConst sel_31)) let1!p)))
(define-fun let143!p () (Poly Int) (PAdd (PMul (PConst sel_32) let140!p) (PMul (PSub (PConst 1) (PConst sel_32)) let1!p)))
(define-fun let139!p () (Poly Int) (PAdd (PMul (PConst sel_33) let136!p) (PMul (PSub (PConst 1) (PConst sel_33)) let1!p)))
(define-fun let135!p () (Poly Int) (PAdd (PMul (PConst sel_34) let132!p) (PMul (PSub (PConst 1) (PConst sel_34)) let1!p)))
(define-fun let131!p () (Poly Int) (PAdd (PMul (PConst sel_35) let128!p) (PMul (PSub (PConst 1) (PConst sel_35)) let1!p)))
(define-fun let127!p () (Poly Int) (PAdd (PMul (PConst sel_36) let124!p) (PMul (PSub (PConst 1) (PConst sel_36)) let1!p)))
(define-fun let123!p () (Poly Int) (PAdd (PMul (PConst sel_37) let120!p) (PMul (PSub (PConst 1) (PConst sel_37)) let1!p)))
(define-fun let119!p () (Poly Int) (PAdd (PMul (PConst sel_38) let116!p) (PMul (PSub (PConst 1) (PConst sel_38)) let1!p)))
(define-fun let115!p () (Poly Int) (PAdd (PMul (PConst sel_39) let112!p) (PMul (PSub (PConst 1) (PConst sel_39)) let1!p)))
(define-fun let111!p () (Poly Int) (PAdd (PMul (PConst sel_40) let108!p) (PMul (PSub (PConst 1) (PConst sel_40)) let1!p)))
(define-fun let187!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let186!p let183!p) let179!p) let175!p) let171!p) let167!p) let163!p) let159!p) let155!p) let151!p) let147!p) let143!p) let139!p) let135!p) let131!p) let127!p) let123!p) let119!p) let115!p) let111!p))
(define-fun let188!p () (Poly Int) (PNeg let187!p))
(define-fun let250!p () (Poly Int) (PAdd (PAdd let249!p let188!p) let107!p))
; native part
(assert (>= fresh_pf19_sub_bit19 0)) ; native 0
(assert (< fresh_pf19_sub_bit19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf18_sub_bit18 0)) ; native 2
(assert (< fresh_pf18_sub_bit18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf17_sub_bit17 0)) ; native 4
(assert (< fresh_pf17_sub_bit17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf16_sub_bit16 0)) ; native 6
(assert (< fresh_pf16_sub_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf15_sub_bit15 0)) ; native 8
(assert (< fresh_pf15_sub_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf14_sub_bit14 0)) ; native 10
(assert (< fresh_pf14_sub_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf13_sub_bit13 0)) ; native 12
(assert (< fresh_pf13_sub_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf12_sub_bit12 0)) ; native 14
(assert (< fresh_pf12_sub_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf11_sub_bit11 0)) ; native 16
(assert (< fresh_pf11_sub_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf10_sub_bit10 0)) ; native 18
(assert (< fresh_pf10_sub_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf9_sub_bit9 0)) ; native 20
(assert (< fresh_pf9_sub_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf8_sub_bit8 0)) ; native 22
(assert (< fresh_pf8_sub_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf7_sub_bit7 0)) ; native 24
(assert (< fresh_pf7_sub_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf6_sub_bit6 0)) ; native 26
(assert (< fresh_pf6_sub_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf5_sub_bit5 0)) ; native 28
(assert (< fresh_pf5_sub_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf4_sub_bit4 0)) ; native 30
(assert (< fresh_pf4_sub_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf3_sub_bit3 0)) ; native 32
(assert (< fresh_pf3_sub_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf2_sub_bit2 0)) ; native 34
(assert (< fresh_pf2_sub_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf1_sub_bit1 0)) ; native 36
(assert (< fresh_pf1_sub_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf0_sub_bit0 0)) ; native 38
(assert (< fresh_pf0_sub_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= fresh_pf20_sub_bit20 0)) ; native 40
(assert (< fresh_pf20_sub_bit20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert let315) ; native 42
(assert let313) ; native 43
(assert let311) ; native 44
(assert let309) ; native 45
(assert let307) ; native 46
(assert let305) ; native 47
(assert let303) ; native 48
(assert let301) ; native 49
(assert let299) ; native 50
(assert let297) ; native 51
(assert let295) ; native 52
(assert let293) ; native 53
(assert let291) ; native 54
(assert let289) ; native 55
(assert let287) ; native 56
(assert let285) ; native 57
(assert let283) ; native 58
(assert let281) ; native 59
(assert let279) ; native 60
(assert let277) ; native 61
(assert let275) ; native 62
(assert let273) ; native 63
(assert (not let106)) ; native 64
; selector definitions
(assert (= sel_1 (ite let247 1 0))) ; def sel_1
(assert (= sel_2 (ite let244 1 0))) ; def sel_2
(assert (= sel_3 (ite let241 1 0))) ; def sel_3
(assert (= sel_4 (ite let238 1 0))) ; def sel_4
(assert (= sel_5 (ite let235 1 0))) ; def sel_5
(assert (= sel_6 (ite let232 1 0))) ; def sel_6
(assert (= sel_7 (ite let229 1 0))) ; def sel_7
(assert (= sel_8 (ite let226 1 0))) ; def sel_8
(assert (= sel_9 (ite let223 1 0))) ; def sel_9
(assert (= sel_10 (ite let220 1 0))) ; def sel_10
(assert (= sel_11 (ite let217 1 0))) ; def sel_11
(assert (= sel_12 (ite let214 1 0))) ; def sel_12
(assert (= sel_13 (ite let211 1 0))) ; def sel_13
(assert (= sel_14 (ite let208 1 0))) ; def sel_14
(assert (= sel_15 (ite let205 1 0))) ; def sel_15
(assert (= sel_16 (ite let202 1 0))) ; def sel_16
(assert (= sel_17 (ite let199 1 0))) ; def sel_17
(assert (= sel_18 (ite let196 1 0))) ; def sel_18
(assert (= sel_19 (ite let193 1 0))) ; def sel_19
(assert (= sel_20 (ite let190 1 0))) ; def sel_20
(assert (= sel_21 (ite let185 1 0))) ; def sel_21
(assert (= sel_22 (ite let182 1 0))) ; def sel_22
(assert (= sel_23 (ite let178 1 0))) ; def sel_23
(assert (= sel_24 (ite let174 1 0))) ; def sel_24
(assert (= sel_25 (ite let170 1 0))) ; def sel_25
(assert (= sel_26 (ite let166 1 0))) ; def sel_26
(assert (= sel_27 (ite let162 1 0))) ; def sel_27
(assert (= sel_28 (ite let158 1 0))) ; def sel_28
(assert (= sel_29 (ite let154 1 0))) ; def sel_29
(assert (= sel_30 (ite let150 1 0))) ; def sel_30
(assert (= sel_31 (ite let146 1 0))) ; def sel_31
(assert (= sel_32 (ite let142 1 0))) ; def sel_32
(assert (= sel_33 (ite let138 1 0))) ; def sel_33
(assert (= sel_34 (ite let134 1 0))) ; def sel_34
(assert (= sel_35 (ite let130 1 0))) ; def sel_35
(assert (= sel_36 (ite let126 1 0))) ; def sel_36
(assert (= sel_37 (ite let122 1 0))) ; def sel_37
(assert (= sel_38 (ite let118 1 0))) ; def sel_38
(assert (= sel_39 (ite let114 1 0))) ; def sel_39
(assert (= sel_40 (ite let110 1 0))) ; def sel_40
; algebraic part
(assert (eqmodP1 let314!p let101!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 42
(assert (eqmodP1 let312!p let96!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 43
(assert (eqmodP1 let310!p let91!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 44
(assert (eqmodP1 let308!p let86!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 45
(assert (eqmodP1 let306!p let81!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 46
(assert (eqmodP1 let304!p let76!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 47
(assert (eqmodP1 let302!p let71!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 48
(assert (eqmodP1 let300!p let66!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 49
(assert (eqmodP1 let298!p let61!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 50
(assert (eqmodP1 let296!p let56!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 51
(assert (eqmodP1 let294!p let51!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 52
(assert (eqmodP1 let292!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 53
(assert (eqmodP1 let290!p let41!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 54
(assert (eqmodP1 let288!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 55
(assert (eqmodP1 let286!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 56
(assert (eqmodP1 let284!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 57
(assert (eqmodP1 let282!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 58
(assert (eqmodP1 let280!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 59
(assert (eqmodP1 let278!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 60
(assert (eqmodP1 let276!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 61
(assert (eqmodP1 let274!p let251!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 62
(assert (eqmodP1 let272!p let250!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 63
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
(check-sat)
(exit)
