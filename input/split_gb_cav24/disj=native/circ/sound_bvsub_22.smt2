; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvsub_22.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 24/24/24/24 disj 0/0/0/0 neg 1/0/1/0 other 46/0/46/0; selectors 44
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
(declare-fun fresh_pf21_sub_bit21 () Int)
(declare-fun b () (_ BitVec 22))
(declare-fun a () (_ BitVec 22))
(declare-fun fresh_pf20_sub_bit20 () Int)
(declare-fun fresh_pf19_sub_bit19 () Int)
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
(declare-fun fresh_pf22_sub_bit22 () Int)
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
(declare-fun sel_43 () Int)
(declare-fun sel_44 () Int)
(define-fun let0 () Int fresh_pf21_sub_bit21)
(define-fun let1 () Int 0)
(define-fun let2 () Int 1)
(define-fun let3 () (_ BitVec 1) #b1)
(define-fun let4 () (_ BitVec 22) b)
(define-fun let5 () (_ BitVec 22) a)
(define-fun let6 () (_ BitVec 22) (bvsub let5 let4))
(define-fun let7 () (_ BitVec 1) ((_ extract 21 21) let6))
(define-fun let8 () Bool (= let7 let3))
(define-fun let9 () Int (ite let8 let2 let1))
(define-fun let10 () Bool (= (mod (- let9 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let11 () Int fresh_pf20_sub_bit20)
(define-fun let12 () (_ BitVec 1) ((_ extract 20 20) let6))
(define-fun let13 () Bool (= let12 let3))
(define-fun let14 () Int (ite let13 let2 let1))
(define-fun let15 () Bool (= (mod (- let14 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Int fresh_pf19_sub_bit19)
(define-fun let17 () (_ BitVec 1) ((_ extract 19 19) let6))
(define-fun let18 () Bool (= let17 let3))
(define-fun let19 () Int (ite let18 let2 let1))
(define-fun let20 () Bool (= (mod (- let19 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int fresh_pf18_sub_bit18)
(define-fun let22 () (_ BitVec 1) ((_ extract 18 18) let6))
(define-fun let23 () Bool (= let22 let3))
(define-fun let24 () Int (ite let23 let2 let1))
(define-fun let25 () Bool (= (mod (- let24 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Int fresh_pf17_sub_bit17)
(define-fun let27 () (_ BitVec 1) ((_ extract 17 17) let6))
(define-fun let28 () Bool (= let27 let3))
(define-fun let29 () Int (ite let28 let2 let1))
(define-fun let30 () Bool (= (mod (- let29 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Int fresh_pf16_sub_bit16)
(define-fun let32 () (_ BitVec 1) ((_ extract 16 16) let6))
(define-fun let33 () Bool (= let32 let3))
(define-fun let34 () Int (ite let33 let2 let1))
(define-fun let35 () Bool (= (mod (- let34 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let36 () Int fresh_pf15_sub_bit15)
(define-fun let37 () (_ BitVec 1) ((_ extract 15 15) let6))
(define-fun let38 () Bool (= let37 let3))
(define-fun let39 () Int (ite let38 let2 let1))
(define-fun let40 () Bool (= (mod (- let39 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Int fresh_pf14_sub_bit14)
(define-fun let42 () (_ BitVec 1) ((_ extract 14 14) let6))
(define-fun let43 () Bool (= let42 let3))
(define-fun let44 () Int (ite let43 let2 let1))
(define-fun let45 () Bool (= (mod (- let44 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Int fresh_pf13_sub_bit13)
(define-fun let47 () (_ BitVec 1) ((_ extract 13 13) let6))
(define-fun let48 () Bool (= let47 let3))
(define-fun let49 () Int (ite let48 let2 let1))
(define-fun let50 () Bool (= (mod (- let49 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let51 () Int fresh_pf12_sub_bit12)
(define-fun let52 () (_ BitVec 1) ((_ extract 12 12) let6))
(define-fun let53 () Bool (= let52 let3))
(define-fun let54 () Int (ite let53 let2 let1))
(define-fun let55 () Bool (= (mod (- let54 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let56 () Int fresh_pf11_sub_bit11)
(define-fun let57 () (_ BitVec 1) ((_ extract 11 11) let6))
(define-fun let58 () Bool (= let57 let3))
(define-fun let59 () Int (ite let58 let2 let1))
(define-fun let60 () Bool (= (mod (- let59 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let61 () Int fresh_pf10_sub_bit10)
(define-fun let62 () (_ BitVec 1) ((_ extract 10 10) let6))
(define-fun let63 () Bool (= let62 let3))
(define-fun let64 () Int (ite let63 let2 let1))
(define-fun let65 () Bool (= (mod (- let64 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let66 () Int fresh_pf9_sub_bit9)
(define-fun let67 () (_ BitVec 1) ((_ extract 9 9) let6))
(define-fun let68 () Bool (= let67 let3))
(define-fun let69 () Int (ite let68 let2 let1))
(define-fun let70 () Bool (= (mod (- let69 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let71 () Int fresh_pf8_sub_bit8)
(define-fun let72 () (_ BitVec 1) ((_ extract 8 8) let6))
(define-fun let73 () Bool (= let72 let3))
(define-fun let74 () Int (ite let73 let2 let1))
(define-fun let75 () Bool (= (mod (- let74 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let76 () Int fresh_pf7_sub_bit7)
(define-fun let77 () (_ BitVec 1) ((_ extract 7 7) let6))
(define-fun let78 () Bool (= let77 let3))
(define-fun let79 () Int (ite let78 let2 let1))
(define-fun let80 () Bool (= (mod (- let79 let76) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let81 () Int fresh_pf6_sub_bit6)
(define-fun let82 () (_ BitVec 1) ((_ extract 6 6) let6))
(define-fun let83 () Bool (= let82 let3))
(define-fun let84 () Int (ite let83 let2 let1))
(define-fun let85 () Bool (= (mod (- let84 let81) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let86 () Int fresh_pf5_sub_bit5)
(define-fun let87 () (_ BitVec 1) ((_ extract 5 5) let6))
(define-fun let88 () Bool (= let87 let3))
(define-fun let89 () Int (ite let88 let2 let1))
(define-fun let90 () Bool (= (mod (- let89 let86) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let91 () Int fresh_pf4_sub_bit4)
(define-fun let92 () (_ BitVec 1) ((_ extract 4 4) let6))
(define-fun let93 () Bool (= let92 let3))
(define-fun let94 () Int (ite let93 let2 let1))
(define-fun let95 () Bool (= (mod (- let94 let91) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let96 () Int fresh_pf3_sub_bit3)
(define-fun let97 () (_ BitVec 1) ((_ extract 3 3) let6))
(define-fun let98 () Bool (= let97 let3))
(define-fun let99 () Int (ite let98 let2 let1))
(define-fun let100 () Bool (= (mod (- let99 let96) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let101 () Int fresh_pf2_sub_bit2)
(define-fun let102 () (_ BitVec 1) ((_ extract 2 2) let6))
(define-fun let103 () Bool (= let102 let3))
(define-fun let104 () Int (ite let103 let2 let1))
(define-fun let105 () Bool (= (mod (- let104 let101) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let106 () Int fresh_pf1_sub_bit1)
(define-fun let107 () (_ BitVec 1) ((_ extract 1 1) let6))
(define-fun let108 () Bool (= let107 let3))
(define-fun let109 () Int (ite let108 let2 let1))
(define-fun let110 () Bool (= (mod (- let109 let106) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let111 () Int fresh_pf0_sub_bit0)
(define-fun let112 () (_ BitVec 1) ((_ extract 0 0) let6))
(define-fun let113 () Bool (= let112 let3))
(define-fun let114 () Int (ite let113 let2 let1))
(define-fun let115 () Bool (= (mod (- let114 let111) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let116 () Bool (and let115 let110 let105 let100 let95 let90 let85 let80 let75 let70 let65 let60 let55 let50 let45 let40 let35 let30 let25 let20 let15 let10))
(define-fun let117 () Int 4194304)
(define-fun let118 () Int 2097152)
(define-fun let119 () (_ BitVec 1) ((_ extract 21 21) let4))
(define-fun let120 () Bool (= let119 let3))
(define-fun let121 () Int (ite let120 let118 let1))
(define-fun let122 () Int 1048576)
(define-fun let123 () (_ BitVec 1) ((_ extract 20 20) let4))
(define-fun let124 () Bool (= let123 let3))
(define-fun let125 () Int (ite let124 let122 let1))
(define-fun let126 () Int 524288)
(define-fun let127 () (_ BitVec 1) ((_ extract 19 19) let4))
(define-fun let128 () Bool (= let127 let3))
(define-fun let129 () Int (ite let128 let126 let1))
(define-fun let130 () Int 262144)
(define-fun let131 () (_ BitVec 1) ((_ extract 18 18) let4))
(define-fun let132 () Bool (= let131 let3))
(define-fun let133 () Int (ite let132 let130 let1))
(define-fun let134 () Int 131072)
(define-fun let135 () (_ BitVec 1) ((_ extract 17 17) let4))
(define-fun let136 () Bool (= let135 let3))
(define-fun let137 () Int (ite let136 let134 let1))
(define-fun let138 () Int 65536)
(define-fun let139 () (_ BitVec 1) ((_ extract 16 16) let4))
(define-fun let140 () Bool (= let139 let3))
(define-fun let141 () Int (ite let140 let138 let1))
(define-fun let142 () Int 32768)
(define-fun let143 () (_ BitVec 1) ((_ extract 15 15) let4))
(define-fun let144 () Bool (= let143 let3))
(define-fun let145 () Int (ite let144 let142 let1))
(define-fun let146 () Int 16384)
(define-fun let147 () (_ BitVec 1) ((_ extract 14 14) let4))
(define-fun let148 () Bool (= let147 let3))
(define-fun let149 () Int (ite let148 let146 let1))
(define-fun let150 () Int 8192)
(define-fun let151 () (_ BitVec 1) ((_ extract 13 13) let4))
(define-fun let152 () Bool (= let151 let3))
(define-fun let153 () Int (ite let152 let150 let1))
(define-fun let154 () Int 4096)
(define-fun let155 () (_ BitVec 1) ((_ extract 12 12) let4))
(define-fun let156 () Bool (= let155 let3))
(define-fun let157 () Int (ite let156 let154 let1))
(define-fun let158 () Int 2048)
(define-fun let159 () (_ BitVec 1) ((_ extract 11 11) let4))
(define-fun let160 () Bool (= let159 let3))
(define-fun let161 () Int (ite let160 let158 let1))
(define-fun let162 () Int 1024)
(define-fun let163 () (_ BitVec 1) ((_ extract 10 10) let4))
(define-fun let164 () Bool (= let163 let3))
(define-fun let165 () Int (ite let164 let162 let1))
(define-fun let166 () Int 512)
(define-fun let167 () (_ BitVec 1) ((_ extract 9 9) let4))
(define-fun let168 () Bool (= let167 let3))
(define-fun let169 () Int (ite let168 let166 let1))
(define-fun let170 () Int 256)
(define-fun let171 () (_ BitVec 1) ((_ extract 8 8) let4))
(define-fun let172 () Bool (= let171 let3))
(define-fun let173 () Int (ite let172 let170 let1))
(define-fun let174 () Int 128)
(define-fun let175 () (_ BitVec 1) ((_ extract 7 7) let4))
(define-fun let176 () Bool (= let175 let3))
(define-fun let177 () Int (ite let176 let174 let1))
(define-fun let178 () Int 64)
(define-fun let179 () (_ BitVec 1) ((_ extract 6 6) let4))
(define-fun let180 () Bool (= let179 let3))
(define-fun let181 () Int (ite let180 let178 let1))
(define-fun let182 () Int 32)
(define-fun let183 () (_ BitVec 1) ((_ extract 5 5) let4))
(define-fun let184 () Bool (= let183 let3))
(define-fun let185 () Int (ite let184 let182 let1))
(define-fun let186 () Int 16)
(define-fun let187 () (_ BitVec 1) ((_ extract 4 4) let4))
(define-fun let188 () Bool (= let187 let3))
(define-fun let189 () Int (ite let188 let186 let1))
(define-fun let190 () Int 8)
(define-fun let191 () (_ BitVec 1) ((_ extract 3 3) let4))
(define-fun let192 () Bool (= let191 let3))
(define-fun let193 () Int (ite let192 let190 let1))
(define-fun let194 () Int 4)
(define-fun let195 () (_ BitVec 1) ((_ extract 2 2) let4))
(define-fun let196 () Bool (= let195 let3))
(define-fun let197 () Int (ite let196 let194 let1))
(define-fun let198 () Int 2)
(define-fun let199 () (_ BitVec 1) ((_ extract 1 1) let4))
(define-fun let200 () Bool (= let199 let3))
(define-fun let201 () Int (ite let200 let198 let1))
(define-fun let202 () (_ BitVec 1) ((_ extract 0 0) let4))
(define-fun let203 () Bool (= let202 let3))
(define-fun let204 () Int (ite let203 let2 let1))
(define-fun let205 () Int (+ let204 let201 let197 let193 let189 let185 let181 let177 let173 let169 let165 let161 let157 let153 let149 let145 let141 let137 let133 let129 let125 let121))
(define-fun let206 () Int (- let205))
(define-fun let207 () (_ BitVec 1) ((_ extract 21 21) let5))
(define-fun let208 () Bool (= let207 let3))
(define-fun let209 () Int (ite let208 let118 let1))
(define-fun let210 () (_ BitVec 1) ((_ extract 20 20) let5))
(define-fun let211 () Bool (= let210 let3))
(define-fun let212 () Int (ite let211 let122 let1))
(define-fun let213 () (_ BitVec 1) ((_ extract 19 19) let5))
(define-fun let214 () Bool (= let213 let3))
(define-fun let215 () Int (ite let214 let126 let1))
(define-fun let216 () (_ BitVec 1) ((_ extract 18 18) let5))
(define-fun let217 () Bool (= let216 let3))
(define-fun let218 () Int (ite let217 let130 let1))
(define-fun let219 () (_ BitVec 1) ((_ extract 17 17) let5))
(define-fun let220 () Bool (= let219 let3))
(define-fun let221 () Int (ite let220 let134 let1))
(define-fun let222 () (_ BitVec 1) ((_ extract 16 16) let5))
(define-fun let223 () Bool (= let222 let3))
(define-fun let224 () Int (ite let223 let138 let1))
(define-fun let225 () (_ BitVec 1) ((_ extract 15 15) let5))
(define-fun let226 () Bool (= let225 let3))
(define-fun let227 () Int (ite let226 let142 let1))
(define-fun let228 () (_ BitVec 1) ((_ extract 14 14) let5))
(define-fun let229 () Bool (= let228 let3))
(define-fun let230 () Int (ite let229 let146 let1))
(define-fun let231 () (_ BitVec 1) ((_ extract 13 13) let5))
(define-fun let232 () Bool (= let231 let3))
(define-fun let233 () Int (ite let232 let150 let1))
(define-fun let234 () (_ BitVec 1) ((_ extract 12 12) let5))
(define-fun let235 () Bool (= let234 let3))
(define-fun let236 () Int (ite let235 let154 let1))
(define-fun let237 () (_ BitVec 1) ((_ extract 11 11) let5))
(define-fun let238 () Bool (= let237 let3))
(define-fun let239 () Int (ite let238 let158 let1))
(define-fun let240 () (_ BitVec 1) ((_ extract 10 10) let5))
(define-fun let241 () Bool (= let240 let3))
(define-fun let242 () Int (ite let241 let162 let1))
(define-fun let243 () (_ BitVec 1) ((_ extract 9 9) let5))
(define-fun let244 () Bool (= let243 let3))
(define-fun let245 () Int (ite let244 let166 let1))
(define-fun let246 () (_ BitVec 1) ((_ extract 8 8) let5))
(define-fun let247 () Bool (= let246 let3))
(define-fun let248 () Int (ite let247 let170 let1))
(define-fun let249 () (_ BitVec 1) ((_ extract 7 7) let5))
(define-fun let250 () Bool (= let249 let3))
(define-fun let251 () Int (ite let250 let174 let1))
(define-fun let252 () (_ BitVec 1) ((_ extract 6 6) let5))
(define-fun let253 () Bool (= let252 let3))
(define-fun let254 () Int (ite let253 let178 let1))
(define-fun let255 () (_ BitVec 1) ((_ extract 5 5) let5))
(define-fun let256 () Bool (= let255 let3))
(define-fun let257 () Int (ite let256 let182 let1))
(define-fun let258 () (_ BitVec 1) ((_ extract 4 4) let5))
(define-fun let259 () Bool (= let258 let3))
(define-fun let260 () Int (ite let259 let186 let1))
(define-fun let261 () (_ BitVec 1) ((_ extract 3 3) let5))
(define-fun let262 () Bool (= let261 let3))
(define-fun let263 () Int (ite let262 let190 let1))
(define-fun let264 () (_ BitVec 1) ((_ extract 2 2) let5))
(define-fun let265 () Bool (= let264 let3))
(define-fun let266 () Int (ite let265 let194 let1))
(define-fun let267 () (_ BitVec 1) ((_ extract 1 1) let5))
(define-fun let268 () Bool (= let267 let3))
(define-fun let269 () Int (ite let268 let198 let1))
(define-fun let270 () (_ BitVec 1) ((_ extract 0 0) let5))
(define-fun let271 () Bool (= let270 let3))
(define-fun let272 () Int (ite let271 let2 let1))
(define-fun let273 () Int (+ let272 let269 let266 let263 let260 let257 let254 let251 let248 let245 let242 let239 let236 let233 let230 let227 let224 let221 let218 let215 let212 let209))
(define-fun let274 () Int (+ let273 let206 let117))
(define-fun let275 () Int fresh_pf22_sub_bit22)
(define-fun let276 () Int (* let275 let117))
(define-fun let277 () Int (* let0 let118))
(define-fun let278 () Int (* let11 let122))
(define-fun let279 () Int (* let16 let126))
(define-fun let280 () Int (* let21 let130))
(define-fun let281 () Int (* let26 let134))
(define-fun let282 () Int (* let31 let138))
(define-fun let283 () Int (* let36 let142))
(define-fun let284 () Int (* let41 let146))
(define-fun let285 () Int (* let46 let150))
(define-fun let286 () Int (* let51 let154))
(define-fun let287 () Int (* let56 let158))
(define-fun let288 () Int (* let61 let162))
(define-fun let289 () Int (* let66 let166))
(define-fun let290 () Int (* let71 let170))
(define-fun let291 () Int (* let76 let174))
(define-fun let292 () Int (* let81 let178))
(define-fun let293 () Int (* let86 let182))
(define-fun let294 () Int (* let91 let186))
(define-fun let295 () Int (* let96 let190))
(define-fun let296 () Int (* let101 let194))
(define-fun let297 () Int (* let106 let198))
(define-fun let298 () Int (+ let111 let297 let296 let295 let294 let293 let292 let291 let290 let289 let288 let287 let286 let285 let284 let283 let282 let281 let280 let279 let278 let277 let276))
(define-fun let299 () Bool (= (mod (- let298 let274) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let300 () Int (* let275 let275))
(define-fun let301 () Bool (= (mod (- let300 let275) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let302 () Int (* let0 let0))
(define-fun let303 () Bool (= (mod (- let302 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let304 () Int (* let11 let11))
(define-fun let305 () Bool (= (mod (- let304 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let306 () Int (* let16 let16))
(define-fun let307 () Bool (= (mod (- let306 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let308 () Int (* let21 let21))
(define-fun let309 () Bool (= (mod (- let308 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let310 () Int (* let26 let26))
(define-fun let311 () Bool (= (mod (- let310 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let312 () Int (* let31 let31))
(define-fun let313 () Bool (= (mod (- let312 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let314 () Int (* let36 let36))
(define-fun let315 () Bool (= (mod (- let314 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let316 () Int (* let41 let41))
(define-fun let317 () Bool (= (mod (- let316 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let318 () Int (* let46 let46))
(define-fun let319 () Bool (= (mod (- let318 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let320 () Int (* let51 let51))
(define-fun let321 () Bool (= (mod (- let320 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let322 () Int (* let56 let56))
(define-fun let323 () Bool (= (mod (- let322 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let324 () Int (* let61 let61))
(define-fun let325 () Bool (= (mod (- let324 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let326 () Int (* let66 let66))
(define-fun let327 () Bool (= (mod (- let326 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let328 () Int (* let71 let71))
(define-fun let329 () Bool (= (mod (- let328 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let330 () Int (* let76 let76))
(define-fun let331 () Bool (= (mod (- let330 let76) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let332 () Int (* let81 let81))
(define-fun let333 () Bool (= (mod (- let332 let81) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let334 () Int (* let86 let86))
(define-fun let335 () Bool (= (mod (- let334 let86) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let336 () Int (* let91 let91))
(define-fun let337 () Bool (= (mod (- let336 let91) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let338 () Int (* let96 let96))
(define-fun let339 () Bool (= (mod (- let338 let96) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let340 () Int (* let101 let101))
(define-fun let341 () Bool (= (mod (- let340 let101) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let342 () Int (* let106 let106))
(define-fun let343 () Bool (= (mod (- let342 let106) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let344 () Int (* let111 let111))
(define-fun let345 () Bool (= (mod (- let344 let111) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let346 () Bool (and let345 let343 let341 let339 let337 let335 let333 let331 let329 let327 let325 let323 let321 let319 let317 let315 let313 let311 let309 let307 let305 let303 let301 let299))
(define-fun let347 () Bool (=> let346 let116))
(define-fun let348 () Bool (not let347))
(define-fun let111!p () (Poly Int) (PConst fresh_pf0_sub_bit0))
(define-fun let344!p () (Poly Int) (PMul let111!p let111!p))
(define-fun let106!p () (Poly Int) (PConst fresh_pf1_sub_bit1))
(define-fun let342!p () (Poly Int) (PMul let106!p let106!p))
(define-fun let101!p () (Poly Int) (PConst fresh_pf2_sub_bit2))
(define-fun let340!p () (Poly Int) (PMul let101!p let101!p))
(define-fun let96!p () (Poly Int) (PConst fresh_pf3_sub_bit3))
(define-fun let338!p () (Poly Int) (PMul let96!p let96!p))
(define-fun let91!p () (Poly Int) (PConst fresh_pf4_sub_bit4))
(define-fun let336!p () (Poly Int) (PMul let91!p let91!p))
(define-fun let86!p () (Poly Int) (PConst fresh_pf5_sub_bit5))
(define-fun let334!p () (Poly Int) (PMul let86!p let86!p))
(define-fun let81!p () (Poly Int) (PConst fresh_pf6_sub_bit6))
(define-fun let332!p () (Poly Int) (PMul let81!p let81!p))
(define-fun let76!p () (Poly Int) (PConst fresh_pf7_sub_bit7))
(define-fun let330!p () (Poly Int) (PMul let76!p let76!p))
(define-fun let71!p () (Poly Int) (PConst fresh_pf8_sub_bit8))
(define-fun let328!p () (Poly Int) (PMul let71!p let71!p))
(define-fun let66!p () (Poly Int) (PConst fresh_pf9_sub_bit9))
(define-fun let326!p () (Poly Int) (PMul let66!p let66!p))
(define-fun let61!p () (Poly Int) (PConst fresh_pf10_sub_bit10))
(define-fun let324!p () (Poly Int) (PMul let61!p let61!p))
(define-fun let56!p () (Poly Int) (PConst fresh_pf11_sub_bit11))
(define-fun let322!p () (Poly Int) (PMul let56!p let56!p))
(define-fun let51!p () (Poly Int) (PConst fresh_pf12_sub_bit12))
(define-fun let320!p () (Poly Int) (PMul let51!p let51!p))
(define-fun let46!p () (Poly Int) (PConst fresh_pf13_sub_bit13))
(define-fun let318!p () (Poly Int) (PMul let46!p let46!p))
(define-fun let41!p () (Poly Int) (PConst fresh_pf14_sub_bit14))
(define-fun let316!p () (Poly Int) (PMul let41!p let41!p))
(define-fun let36!p () (Poly Int) (PConst fresh_pf15_sub_bit15))
(define-fun let314!p () (Poly Int) (PMul let36!p let36!p))
(define-fun let31!p () (Poly Int) (PConst fresh_pf16_sub_bit16))
(define-fun let312!p () (Poly Int) (PMul let31!p let31!p))
(define-fun let26!p () (Poly Int) (PConst fresh_pf17_sub_bit17))
(define-fun let310!p () (Poly Int) (PMul let26!p let26!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf18_sub_bit18))
(define-fun let308!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf19_sub_bit19))
(define-fun let306!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let11!p () (Poly Int) (PConst fresh_pf20_sub_bit20))
(define-fun let304!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf21_sub_bit21))
(define-fun let302!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let275!p () (Poly Int) (PConst fresh_pf22_sub_bit22))
(define-fun let300!p () (Poly Int) (PMul let275!p let275!p))
(define-fun let198!p () (Poly Int) (PConst 2))
(define-fun let297!p () (Poly Int) (PMul let106!p let198!p))
(define-fun let194!p () (Poly Int) (PConst 4))
(define-fun let296!p () (Poly Int) (PMul let101!p let194!p))
(define-fun let190!p () (Poly Int) (PConst 8))
(define-fun let295!p () (Poly Int) (PMul let96!p let190!p))
(define-fun let186!p () (Poly Int) (PConst 16))
(define-fun let294!p () (Poly Int) (PMul let91!p let186!p))
(define-fun let182!p () (Poly Int) (PConst 32))
(define-fun let293!p () (Poly Int) (PMul let86!p let182!p))
(define-fun let178!p () (Poly Int) (PConst 64))
(define-fun let292!p () (Poly Int) (PMul let81!p let178!p))
(define-fun let174!p () (Poly Int) (PConst 128))
(define-fun let291!p () (Poly Int) (PMul let76!p let174!p))
(define-fun let170!p () (Poly Int) (PConst 256))
(define-fun let290!p () (Poly Int) (PMul let71!p let170!p))
(define-fun let166!p () (Poly Int) (PConst 512))
(define-fun let289!p () (Poly Int) (PMul let66!p let166!p))
(define-fun let162!p () (Poly Int) (PConst 1024))
(define-fun let288!p () (Poly Int) (PMul let61!p let162!p))
(define-fun let158!p () (Poly Int) (PConst 2048))
(define-fun let287!p () (Poly Int) (PMul let56!p let158!p))
(define-fun let154!p () (Poly Int) (PConst 4096))
(define-fun let286!p () (Poly Int) (PMul let51!p let154!p))
(define-fun let150!p () (Poly Int) (PConst 8192))
(define-fun let285!p () (Poly Int) (PMul let46!p let150!p))
(define-fun let146!p () (Poly Int) (PConst 16384))
(define-fun let284!p () (Poly Int) (PMul let41!p let146!p))
(define-fun let142!p () (Poly Int) (PConst 32768))
(define-fun let283!p () (Poly Int) (PMul let36!p let142!p))
(define-fun let138!p () (Poly Int) (PConst 65536))
(define-fun let282!p () (Poly Int) (PMul let31!p let138!p))
(define-fun let134!p () (Poly Int) (PConst 131072))
(define-fun let281!p () (Poly Int) (PMul let26!p let134!p))
(define-fun let130!p () (Poly Int) (PConst 262144))
(define-fun let280!p () (Poly Int) (PMul let21!p let130!p))
(define-fun let126!p () (Poly Int) (PConst 524288))
(define-fun let279!p () (Poly Int) (PMul let16!p let126!p))
(define-fun let122!p () (Poly Int) (PConst 1048576))
(define-fun let278!p () (Poly Int) (PMul let11!p let122!p))
(define-fun let118!p () (Poly Int) (PConst 2097152))
(define-fun let277!p () (Poly Int) (PMul let0!p let118!p))
(define-fun let117!p () (Poly Int) (PConst 4194304))
(define-fun let276!p () (Poly Int) (PMul let275!p let117!p))
(define-fun let298!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let111!p let297!p) let296!p) let295!p) let294!p) let293!p) let292!p) let291!p) let290!p) let289!p) let288!p) let287!p) let286!p) let285!p) let284!p) let283!p) let282!p) let281!p) let280!p) let279!p) let278!p) let277!p) let276!p))
(define-fun let2!p () (Poly Int) (PConst 1))
(define-fun let1!p () (Poly Int) (PConst 0))
(define-fun let272!p () (Poly Int) (PAdd (PMul (PConst sel_1) let2!p) (PMul (PSub (PConst 1) (PConst sel_1)) let1!p)))
(define-fun let269!p () (Poly Int) (PAdd (PMul (PConst sel_2) let198!p) (PMul (PSub (PConst 1) (PConst sel_2)) let1!p)))
(define-fun let266!p () (Poly Int) (PAdd (PMul (PConst sel_3) let194!p) (PMul (PSub (PConst 1) (PConst sel_3)) let1!p)))
(define-fun let263!p () (Poly Int) (PAdd (PMul (PConst sel_4) let190!p) (PMul (PSub (PConst 1) (PConst sel_4)) let1!p)))
(define-fun let260!p () (Poly Int) (PAdd (PMul (PConst sel_5) let186!p) (PMul (PSub (PConst 1) (PConst sel_5)) let1!p)))
(define-fun let257!p () (Poly Int) (PAdd (PMul (PConst sel_6) let182!p) (PMul (PSub (PConst 1) (PConst sel_6)) let1!p)))
(define-fun let254!p () (Poly Int) (PAdd (PMul (PConst sel_7) let178!p) (PMul (PSub (PConst 1) (PConst sel_7)) let1!p)))
(define-fun let251!p () (Poly Int) (PAdd (PMul (PConst sel_8) let174!p) (PMul (PSub (PConst 1) (PConst sel_8)) let1!p)))
(define-fun let248!p () (Poly Int) (PAdd (PMul (PConst sel_9) let170!p) (PMul (PSub (PConst 1) (PConst sel_9)) let1!p)))
(define-fun let245!p () (Poly Int) (PAdd (PMul (PConst sel_10) let166!p) (PMul (PSub (PConst 1) (PConst sel_10)) let1!p)))
(define-fun let242!p () (Poly Int) (PAdd (PMul (PConst sel_11) let162!p) (PMul (PSub (PConst 1) (PConst sel_11)) let1!p)))
(define-fun let239!p () (Poly Int) (PAdd (PMul (PConst sel_12) let158!p) (PMul (PSub (PConst 1) (PConst sel_12)) let1!p)))
(define-fun let236!p () (Poly Int) (PAdd (PMul (PConst sel_13) let154!p) (PMul (PSub (PConst 1) (PConst sel_13)) let1!p)))
(define-fun let233!p () (Poly Int) (PAdd (PMul (PConst sel_14) let150!p) (PMul (PSub (PConst 1) (PConst sel_14)) let1!p)))
(define-fun let230!p () (Poly Int) (PAdd (PMul (PConst sel_15) let146!p) (PMul (PSub (PConst 1) (PConst sel_15)) let1!p)))
(define-fun let227!p () (Poly Int) (PAdd (PMul (PConst sel_16) let142!p) (PMul (PSub (PConst 1) (PConst sel_16)) let1!p)))
(define-fun let224!p () (Poly Int) (PAdd (PMul (PConst sel_17) let138!p) (PMul (PSub (PConst 1) (PConst sel_17)) let1!p)))
(define-fun let221!p () (Poly Int) (PAdd (PMul (PConst sel_18) let134!p) (PMul (PSub (PConst 1) (PConst sel_18)) let1!p)))
(define-fun let218!p () (Poly Int) (PAdd (PMul (PConst sel_19) let130!p) (PMul (PSub (PConst 1) (PConst sel_19)) let1!p)))
(define-fun let215!p () (Poly Int) (PAdd (PMul (PConst sel_20) let126!p) (PMul (PSub (PConst 1) (PConst sel_20)) let1!p)))
(define-fun let212!p () (Poly Int) (PAdd (PMul (PConst sel_21) let122!p) (PMul (PSub (PConst 1) (PConst sel_21)) let1!p)))
(define-fun let209!p () (Poly Int) (PAdd (PMul (PConst sel_22) let118!p) (PMul (PSub (PConst 1) (PConst sel_22)) let1!p)))
(define-fun let273!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let272!p let269!p) let266!p) let263!p) let260!p) let257!p) let254!p) let251!p) let248!p) let245!p) let242!p) let239!p) let236!p) let233!p) let230!p) let227!p) let224!p) let221!p) let218!p) let215!p) let212!p) let209!p))
(define-fun let204!p () (Poly Int) (PAdd (PMul (PConst sel_23) let2!p) (PMul (PSub (PConst 1) (PConst sel_23)) let1!p)))
(define-fun let201!p () (Poly Int) (PAdd (PMul (PConst sel_24) let198!p) (PMul (PSub (PConst 1) (PConst sel_24)) let1!p)))
(define-fun let197!p () (Poly Int) (PAdd (PMul (PConst sel_25) let194!p) (PMul (PSub (PConst 1) (PConst sel_25)) let1!p)))
(define-fun let193!p () (Poly Int) (PAdd (PMul (PConst sel_26) let190!p) (PMul (PSub (PConst 1) (PConst sel_26)) let1!p)))
(define-fun let189!p () (Poly Int) (PAdd (PMul (PConst sel_27) let186!p) (PMul (PSub (PConst 1) (PConst sel_27)) let1!p)))
(define-fun let185!p () (Poly Int) (PAdd (PMul (PConst sel_28) let182!p) (PMul (PSub (PConst 1) (PConst sel_28)) let1!p)))
(define-fun let181!p () (Poly Int) (PAdd (PMul (PConst sel_29) let178!p) (PMul (PSub (PConst 1) (PConst sel_29)) let1!p)))
(define-fun let177!p () (Poly Int) (PAdd (PMul (PConst sel_30) let174!p) (PMul (PSub (PConst 1) (PConst sel_30)) let1!p)))
(define-fun let173!p () (Poly Int) (PAdd (PMul (PConst sel_31) let170!p) (PMul (PSub (PConst 1) (PConst sel_31)) let1!p)))
(define-fun let169!p () (Poly Int) (PAdd (PMul (PConst sel_32) let166!p) (PMul (PSub (PConst 1) (PConst sel_32)) let1!p)))
(define-fun let165!p () (Poly Int) (PAdd (PMul (PConst sel_33) let162!p) (PMul (PSub (PConst 1) (PConst sel_33)) let1!p)))
(define-fun let161!p () (Poly Int) (PAdd (PMul (PConst sel_34) let158!p) (PMul (PSub (PConst 1) (PConst sel_34)) let1!p)))
(define-fun let157!p () (Poly Int) (PAdd (PMul (PConst sel_35) let154!p) (PMul (PSub (PConst 1) (PConst sel_35)) let1!p)))
(define-fun let153!p () (Poly Int) (PAdd (PMul (PConst sel_36) let150!p) (PMul (PSub (PConst 1) (PConst sel_36)) let1!p)))
(define-fun let149!p () (Poly Int) (PAdd (PMul (PConst sel_37) let146!p) (PMul (PSub (PConst 1) (PConst sel_37)) let1!p)))
(define-fun let145!p () (Poly Int) (PAdd (PMul (PConst sel_38) let142!p) (PMul (PSub (PConst 1) (PConst sel_38)) let1!p)))
(define-fun let141!p () (Poly Int) (PAdd (PMul (PConst sel_39) let138!p) (PMul (PSub (PConst 1) (PConst sel_39)) let1!p)))
(define-fun let137!p () (Poly Int) (PAdd (PMul (PConst sel_40) let134!p) (PMul (PSub (PConst 1) (PConst sel_40)) let1!p)))
(define-fun let133!p () (Poly Int) (PAdd (PMul (PConst sel_41) let130!p) (PMul (PSub (PConst 1) (PConst sel_41)) let1!p)))
(define-fun let129!p () (Poly Int) (PAdd (PMul (PConst sel_42) let126!p) (PMul (PSub (PConst 1) (PConst sel_42)) let1!p)))
(define-fun let125!p () (Poly Int) (PAdd (PMul (PConst sel_43) let122!p) (PMul (PSub (PConst 1) (PConst sel_43)) let1!p)))
(define-fun let121!p () (Poly Int) (PAdd (PMul (PConst sel_44) let118!p) (PMul (PSub (PConst 1) (PConst sel_44)) let1!p)))
(define-fun let205!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let204!p let201!p) let197!p) let193!p) let189!p) let185!p) let181!p) let177!p) let173!p) let169!p) let165!p) let161!p) let157!p) let153!p) let149!p) let145!p) let141!p) let137!p) let133!p) let129!p) let125!p) let121!p))
(define-fun let206!p () (Poly Int) (PNeg let205!p))
(define-fun let274!p () (Poly Int) (PAdd (PAdd let273!p let206!p) let117!p))
; native part
(assert (>= fresh_pf21_sub_bit21 0)) ; native 0
(assert (< fresh_pf21_sub_bit21 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf20_sub_bit20 0)) ; native 2
(assert (< fresh_pf20_sub_bit20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf19_sub_bit19 0)) ; native 4
(assert (< fresh_pf19_sub_bit19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf18_sub_bit18 0)) ; native 6
(assert (< fresh_pf18_sub_bit18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf17_sub_bit17 0)) ; native 8
(assert (< fresh_pf17_sub_bit17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf16_sub_bit16 0)) ; native 10
(assert (< fresh_pf16_sub_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf15_sub_bit15 0)) ; native 12
(assert (< fresh_pf15_sub_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf14_sub_bit14 0)) ; native 14
(assert (< fresh_pf14_sub_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf13_sub_bit13 0)) ; native 16
(assert (< fresh_pf13_sub_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf12_sub_bit12 0)) ; native 18
(assert (< fresh_pf12_sub_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf11_sub_bit11 0)) ; native 20
(assert (< fresh_pf11_sub_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf10_sub_bit10 0)) ; native 22
(assert (< fresh_pf10_sub_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf9_sub_bit9 0)) ; native 24
(assert (< fresh_pf9_sub_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf8_sub_bit8 0)) ; native 26
(assert (< fresh_pf8_sub_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf7_sub_bit7 0)) ; native 28
(assert (< fresh_pf7_sub_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf6_sub_bit6 0)) ; native 30
(assert (< fresh_pf6_sub_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf5_sub_bit5 0)) ; native 32
(assert (< fresh_pf5_sub_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf4_sub_bit4 0)) ; native 34
(assert (< fresh_pf4_sub_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf3_sub_bit3 0)) ; native 36
(assert (< fresh_pf3_sub_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf2_sub_bit2 0)) ; native 38
(assert (< fresh_pf2_sub_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= fresh_pf1_sub_bit1 0)) ; native 40
(assert (< fresh_pf1_sub_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= fresh_pf0_sub_bit0 0)) ; native 42
(assert (< fresh_pf0_sub_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= fresh_pf22_sub_bit22 0)) ; native 44
(assert (< fresh_pf22_sub_bit22 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert let345) ; native 46
(assert let343) ; native 47
(assert let341) ; native 48
(assert let339) ; native 49
(assert let337) ; native 50
(assert let335) ; native 51
(assert let333) ; native 52
(assert let331) ; native 53
(assert let329) ; native 54
(assert let327) ; native 55
(assert let325) ; native 56
(assert let323) ; native 57
(assert let321) ; native 58
(assert let319) ; native 59
(assert let317) ; native 60
(assert let315) ; native 61
(assert let313) ; native 62
(assert let311) ; native 63
(assert let309) ; native 64
(assert let307) ; native 65
(assert let305) ; native 66
(assert let303) ; native 67
(assert let301) ; native 68
(assert let299) ; native 69
(assert (not let116)) ; native 70
; selector definitions
(assert (= sel_1 (ite let271 1 0))) ; def sel_1
(assert (= sel_2 (ite let268 1 0))) ; def sel_2
(assert (= sel_3 (ite let265 1 0))) ; def sel_3
(assert (= sel_4 (ite let262 1 0))) ; def sel_4
(assert (= sel_5 (ite let259 1 0))) ; def sel_5
(assert (= sel_6 (ite let256 1 0))) ; def sel_6
(assert (= sel_7 (ite let253 1 0))) ; def sel_7
(assert (= sel_8 (ite let250 1 0))) ; def sel_8
(assert (= sel_9 (ite let247 1 0))) ; def sel_9
(assert (= sel_10 (ite let244 1 0))) ; def sel_10
(assert (= sel_11 (ite let241 1 0))) ; def sel_11
(assert (= sel_12 (ite let238 1 0))) ; def sel_12
(assert (= sel_13 (ite let235 1 0))) ; def sel_13
(assert (= sel_14 (ite let232 1 0))) ; def sel_14
(assert (= sel_15 (ite let229 1 0))) ; def sel_15
(assert (= sel_16 (ite let226 1 0))) ; def sel_16
(assert (= sel_17 (ite let223 1 0))) ; def sel_17
(assert (= sel_18 (ite let220 1 0))) ; def sel_18
(assert (= sel_19 (ite let217 1 0))) ; def sel_19
(assert (= sel_20 (ite let214 1 0))) ; def sel_20
(assert (= sel_21 (ite let211 1 0))) ; def sel_21
(assert (= sel_22 (ite let208 1 0))) ; def sel_22
(assert (= sel_23 (ite let203 1 0))) ; def sel_23
(assert (= sel_24 (ite let200 1 0))) ; def sel_24
(assert (= sel_25 (ite let196 1 0))) ; def sel_25
(assert (= sel_26 (ite let192 1 0))) ; def sel_26
(assert (= sel_27 (ite let188 1 0))) ; def sel_27
(assert (= sel_28 (ite let184 1 0))) ; def sel_28
(assert (= sel_29 (ite let180 1 0))) ; def sel_29
(assert (= sel_30 (ite let176 1 0))) ; def sel_30
(assert (= sel_31 (ite let172 1 0))) ; def sel_31
(assert (= sel_32 (ite let168 1 0))) ; def sel_32
(assert (= sel_33 (ite let164 1 0))) ; def sel_33
(assert (= sel_34 (ite let160 1 0))) ; def sel_34
(assert (= sel_35 (ite let156 1 0))) ; def sel_35
(assert (= sel_36 (ite let152 1 0))) ; def sel_36
(assert (= sel_37 (ite let148 1 0))) ; def sel_37
(assert (= sel_38 (ite let144 1 0))) ; def sel_38
(assert (= sel_39 (ite let140 1 0))) ; def sel_39
(assert (= sel_40 (ite let136 1 0))) ; def sel_40
(assert (= sel_41 (ite let132 1 0))) ; def sel_41
(assert (= sel_42 (ite let128 1 0))) ; def sel_42
(assert (= sel_43 (ite let124 1 0))) ; def sel_43
(assert (= sel_44 (ite let120 1 0))) ; def sel_44
; algebraic part
(assert (eqmodP1 let344!p let111!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 46
(assert (eqmodP1 let342!p let106!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 47
(assert (eqmodP1 let340!p let101!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 48
(assert (eqmodP1 let338!p let96!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 49
(assert (eqmodP1 let336!p let91!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 50
(assert (eqmodP1 let334!p let86!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 51
(assert (eqmodP1 let332!p let81!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 52
(assert (eqmodP1 let330!p let76!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 53
(assert (eqmodP1 let328!p let71!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 54
(assert (eqmodP1 let326!p let66!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 55
(assert (eqmodP1 let324!p let61!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 56
(assert (eqmodP1 let322!p let56!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 57
(assert (eqmodP1 let320!p let51!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 58
(assert (eqmodP1 let318!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 59
(assert (eqmodP1 let316!p let41!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 60
(assert (eqmodP1 let314!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 61
(assert (eqmodP1 let312!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 62
(assert (eqmodP1 let310!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 63
(assert (eqmodP1 let308!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 64
(assert (eqmodP1 let306!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 65
(assert (eqmodP1 let304!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 66
(assert (eqmodP1 let302!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 67
(assert (eqmodP1 let300!p let275!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 68
(assert (eqmodP1 let298!p let274!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 69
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
(assert (eqP (PMul (PConst sel_43) (PSub (PConst sel_43) (PConst 1))) (PConst 0))) ; selfact sel_43
(assert (eqP (PMul (PConst sel_44) (PSub (PConst sel_44) (PConst 1))) (PConst 0))) ; selfact sel_44
(check-sat)
(exit)
