; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvugt_22.smt2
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
(declare-fun b () (_ BitVec 22))
(declare-fun a () (_ BitVec 22))
(declare-fun fresh_pf22_cmp_bit22 () Int)
(declare-fun fresh_pf21_cmp_bit21 () Int)
(declare-fun fresh_pf20_cmp_bit20 () Int)
(declare-fun fresh_pf19_cmp_bit19 () Int)
(declare-fun fresh_pf18_cmp_bit18 () Int)
(declare-fun fresh_pf17_cmp_bit17 () Int)
(declare-fun fresh_pf16_cmp_bit16 () Int)
(declare-fun fresh_pf15_cmp_bit15 () Int)
(declare-fun fresh_pf14_cmp_bit14 () Int)
(declare-fun fresh_pf13_cmp_bit13 () Int)
(declare-fun fresh_pf12_cmp_bit12 () Int)
(declare-fun fresh_pf11_cmp_bit11 () Int)
(declare-fun fresh_pf10_cmp_bit10 () Int)
(declare-fun fresh_pf9_cmp_bit9 () Int)
(declare-fun fresh_pf8_cmp_bit8 () Int)
(declare-fun fresh_pf7_cmp_bit7 () Int)
(declare-fun fresh_pf6_cmp_bit6 () Int)
(declare-fun fresh_pf5_cmp_bit5 () Int)
(declare-fun fresh_pf4_cmp_bit4 () Int)
(declare-fun fresh_pf3_cmp_bit3 () Int)
(declare-fun fresh_pf2_cmp_bit2 () Int)
(declare-fun fresh_pf1_cmp_bit1 () Int)
(declare-fun fresh_pf0_cmp_bit0 () Int)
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
(define-fun let0 () (_ BitVec 22) b)
(define-fun let1 () (_ BitVec 22) a)
(define-fun let2 () Bool (bvugt let1 let0))
(define-fun let3 () Int fresh_pf22_cmp_bit22)
(define-fun let4 () Int 1)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Bool (= let5 let2))
(define-fun let7 () Int (* let3 let3))
(define-fun let8 () Bool (= (mod (- let7 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Bool (and let8 let6))
(define-fun let10 () Int 4194303)
(define-fun let11 () Int 0)
(define-fun let12 () Int 2097152)
(define-fun let13 () (_ BitVec 1) #b1)
(define-fun let14 () (_ BitVec 1) ((_ extract 21 21) let0))
(define-fun let15 () Bool (= let14 let13))
(define-fun let16 () Int (ite let15 let12 let11))
(define-fun let17 () Int 1048576)
(define-fun let18 () (_ BitVec 1) ((_ extract 20 20) let0))
(define-fun let19 () Bool (= let18 let13))
(define-fun let20 () Int (ite let19 let17 let11))
(define-fun let21 () Int 524288)
(define-fun let22 () (_ BitVec 1) ((_ extract 19 19) let0))
(define-fun let23 () Bool (= let22 let13))
(define-fun let24 () Int (ite let23 let21 let11))
(define-fun let25 () Int 262144)
(define-fun let26 () (_ BitVec 1) ((_ extract 18 18) let0))
(define-fun let27 () Bool (= let26 let13))
(define-fun let28 () Int (ite let27 let25 let11))
(define-fun let29 () Int 131072)
(define-fun let30 () (_ BitVec 1) ((_ extract 17 17) let0))
(define-fun let31 () Bool (= let30 let13))
(define-fun let32 () Int (ite let31 let29 let11))
(define-fun let33 () Int 65536)
(define-fun let34 () (_ BitVec 1) ((_ extract 16 16) let0))
(define-fun let35 () Bool (= let34 let13))
(define-fun let36 () Int (ite let35 let33 let11))
(define-fun let37 () Int 32768)
(define-fun let38 () (_ BitVec 1) ((_ extract 15 15) let0))
(define-fun let39 () Bool (= let38 let13))
(define-fun let40 () Int (ite let39 let37 let11))
(define-fun let41 () Int 16384)
(define-fun let42 () (_ BitVec 1) ((_ extract 14 14) let0))
(define-fun let43 () Bool (= let42 let13))
(define-fun let44 () Int (ite let43 let41 let11))
(define-fun let45 () Int 8192)
(define-fun let46 () (_ BitVec 1) ((_ extract 13 13) let0))
(define-fun let47 () Bool (= let46 let13))
(define-fun let48 () Int (ite let47 let45 let11))
(define-fun let49 () Int 4096)
(define-fun let50 () (_ BitVec 1) ((_ extract 12 12) let0))
(define-fun let51 () Bool (= let50 let13))
(define-fun let52 () Int (ite let51 let49 let11))
(define-fun let53 () Int 2048)
(define-fun let54 () (_ BitVec 1) ((_ extract 11 11) let0))
(define-fun let55 () Bool (= let54 let13))
(define-fun let56 () Int (ite let55 let53 let11))
(define-fun let57 () Int 1024)
(define-fun let58 () (_ BitVec 1) ((_ extract 10 10) let0))
(define-fun let59 () Bool (= let58 let13))
(define-fun let60 () Int (ite let59 let57 let11))
(define-fun let61 () Int 512)
(define-fun let62 () (_ BitVec 1) ((_ extract 9 9) let0))
(define-fun let63 () Bool (= let62 let13))
(define-fun let64 () Int (ite let63 let61 let11))
(define-fun let65 () Int 256)
(define-fun let66 () (_ BitVec 1) ((_ extract 8 8) let0))
(define-fun let67 () Bool (= let66 let13))
(define-fun let68 () Int (ite let67 let65 let11))
(define-fun let69 () Int 128)
(define-fun let70 () (_ BitVec 1) ((_ extract 7 7) let0))
(define-fun let71 () Bool (= let70 let13))
(define-fun let72 () Int (ite let71 let69 let11))
(define-fun let73 () Int 64)
(define-fun let74 () (_ BitVec 1) ((_ extract 6 6) let0))
(define-fun let75 () Bool (= let74 let13))
(define-fun let76 () Int (ite let75 let73 let11))
(define-fun let77 () Int 32)
(define-fun let78 () (_ BitVec 1) ((_ extract 5 5) let0))
(define-fun let79 () Bool (= let78 let13))
(define-fun let80 () Int (ite let79 let77 let11))
(define-fun let81 () Int 16)
(define-fun let82 () (_ BitVec 1) ((_ extract 4 4) let0))
(define-fun let83 () Bool (= let82 let13))
(define-fun let84 () Int (ite let83 let81 let11))
(define-fun let85 () Int 8)
(define-fun let86 () (_ BitVec 1) ((_ extract 3 3) let0))
(define-fun let87 () Bool (= let86 let13))
(define-fun let88 () Int (ite let87 let85 let11))
(define-fun let89 () Int 4)
(define-fun let90 () (_ BitVec 1) ((_ extract 2 2) let0))
(define-fun let91 () Bool (= let90 let13))
(define-fun let92 () Int (ite let91 let89 let11))
(define-fun let93 () Int 2)
(define-fun let94 () (_ BitVec 1) ((_ extract 1 1) let0))
(define-fun let95 () Bool (= let94 let13))
(define-fun let96 () Int (ite let95 let93 let11))
(define-fun let97 () (_ BitVec 1) ((_ extract 0 0) let0))
(define-fun let98 () Bool (= let97 let13))
(define-fun let99 () Int (ite let98 let4 let11))
(define-fun let100 () Int (+ let99 let96 let92 let88 let84 let80 let76 let72 let68 let64 let60 let56 let52 let48 let44 let40 let36 let32 let28 let24 let20 let16))
(define-fun let101 () Int (- let100))
(define-fun let102 () (_ BitVec 1) ((_ extract 21 21) let1))
(define-fun let103 () Bool (= let102 let13))
(define-fun let104 () Int (ite let103 let12 let11))
(define-fun let105 () (_ BitVec 1) ((_ extract 20 20) let1))
(define-fun let106 () Bool (= let105 let13))
(define-fun let107 () Int (ite let106 let17 let11))
(define-fun let108 () (_ BitVec 1) ((_ extract 19 19) let1))
(define-fun let109 () Bool (= let108 let13))
(define-fun let110 () Int (ite let109 let21 let11))
(define-fun let111 () (_ BitVec 1) ((_ extract 18 18) let1))
(define-fun let112 () Bool (= let111 let13))
(define-fun let113 () Int (ite let112 let25 let11))
(define-fun let114 () (_ BitVec 1) ((_ extract 17 17) let1))
(define-fun let115 () Bool (= let114 let13))
(define-fun let116 () Int (ite let115 let29 let11))
(define-fun let117 () (_ BitVec 1) ((_ extract 16 16) let1))
(define-fun let118 () Bool (= let117 let13))
(define-fun let119 () Int (ite let118 let33 let11))
(define-fun let120 () (_ BitVec 1) ((_ extract 15 15) let1))
(define-fun let121 () Bool (= let120 let13))
(define-fun let122 () Int (ite let121 let37 let11))
(define-fun let123 () (_ BitVec 1) ((_ extract 14 14) let1))
(define-fun let124 () Bool (= let123 let13))
(define-fun let125 () Int (ite let124 let41 let11))
(define-fun let126 () (_ BitVec 1) ((_ extract 13 13) let1))
(define-fun let127 () Bool (= let126 let13))
(define-fun let128 () Int (ite let127 let45 let11))
(define-fun let129 () (_ BitVec 1) ((_ extract 12 12) let1))
(define-fun let130 () Bool (= let129 let13))
(define-fun let131 () Int (ite let130 let49 let11))
(define-fun let132 () (_ BitVec 1) ((_ extract 11 11) let1))
(define-fun let133 () Bool (= let132 let13))
(define-fun let134 () Int (ite let133 let53 let11))
(define-fun let135 () (_ BitVec 1) ((_ extract 10 10) let1))
(define-fun let136 () Bool (= let135 let13))
(define-fun let137 () Int (ite let136 let57 let11))
(define-fun let138 () (_ BitVec 1) ((_ extract 9 9) let1))
(define-fun let139 () Bool (= let138 let13))
(define-fun let140 () Int (ite let139 let61 let11))
(define-fun let141 () (_ BitVec 1) ((_ extract 8 8) let1))
(define-fun let142 () Bool (= let141 let13))
(define-fun let143 () Int (ite let142 let65 let11))
(define-fun let144 () (_ BitVec 1) ((_ extract 7 7) let1))
(define-fun let145 () Bool (= let144 let13))
(define-fun let146 () Int (ite let145 let69 let11))
(define-fun let147 () (_ BitVec 1) ((_ extract 6 6) let1))
(define-fun let148 () Bool (= let147 let13))
(define-fun let149 () Int (ite let148 let73 let11))
(define-fun let150 () (_ BitVec 1) ((_ extract 5 5) let1))
(define-fun let151 () Bool (= let150 let13))
(define-fun let152 () Int (ite let151 let77 let11))
(define-fun let153 () (_ BitVec 1) ((_ extract 4 4) let1))
(define-fun let154 () Bool (= let153 let13))
(define-fun let155 () Int (ite let154 let81 let11))
(define-fun let156 () (_ BitVec 1) ((_ extract 3 3) let1))
(define-fun let157 () Bool (= let156 let13))
(define-fun let158 () Int (ite let157 let85 let11))
(define-fun let159 () (_ BitVec 1) ((_ extract 2 2) let1))
(define-fun let160 () Bool (= let159 let13))
(define-fun let161 () Int (ite let160 let89 let11))
(define-fun let162 () (_ BitVec 1) ((_ extract 1 1) let1))
(define-fun let163 () Bool (= let162 let13))
(define-fun let164 () Int (ite let163 let93 let11))
(define-fun let165 () (_ BitVec 1) ((_ extract 0 0) let1))
(define-fun let166 () Bool (= let165 let13))
(define-fun let167 () Int (ite let166 let4 let11))
(define-fun let168 () Int (+ let167 let164 let161 let158 let155 let152 let149 let146 let143 let140 let137 let134 let131 let128 let125 let122 let119 let116 let113 let110 let107 let104))
(define-fun let169 () Int (+ let168 let101 let10))
(define-fun let170 () Int 4194304)
(define-fun let171 () Int (* let3 let170))
(define-fun let172 () Int fresh_pf21_cmp_bit21)
(define-fun let173 () Int (* let172 let12))
(define-fun let174 () Int fresh_pf20_cmp_bit20)
(define-fun let175 () Int (* let174 let17))
(define-fun let176 () Int fresh_pf19_cmp_bit19)
(define-fun let177 () Int (* let176 let21))
(define-fun let178 () Int fresh_pf18_cmp_bit18)
(define-fun let179 () Int (* let178 let25))
(define-fun let180 () Int fresh_pf17_cmp_bit17)
(define-fun let181 () Int (* let180 let29))
(define-fun let182 () Int fresh_pf16_cmp_bit16)
(define-fun let183 () Int (* let182 let33))
(define-fun let184 () Int fresh_pf15_cmp_bit15)
(define-fun let185 () Int (* let184 let37))
(define-fun let186 () Int fresh_pf14_cmp_bit14)
(define-fun let187 () Int (* let186 let41))
(define-fun let188 () Int fresh_pf13_cmp_bit13)
(define-fun let189 () Int (* let188 let45))
(define-fun let190 () Int fresh_pf12_cmp_bit12)
(define-fun let191 () Int (* let190 let49))
(define-fun let192 () Int fresh_pf11_cmp_bit11)
(define-fun let193 () Int (* let192 let53))
(define-fun let194 () Int fresh_pf10_cmp_bit10)
(define-fun let195 () Int (* let194 let57))
(define-fun let196 () Int fresh_pf9_cmp_bit9)
(define-fun let197 () Int (* let196 let61))
(define-fun let198 () Int fresh_pf8_cmp_bit8)
(define-fun let199 () Int (* let198 let65))
(define-fun let200 () Int fresh_pf7_cmp_bit7)
(define-fun let201 () Int (* let200 let69))
(define-fun let202 () Int fresh_pf6_cmp_bit6)
(define-fun let203 () Int (* let202 let73))
(define-fun let204 () Int fresh_pf5_cmp_bit5)
(define-fun let205 () Int (* let204 let77))
(define-fun let206 () Int fresh_pf4_cmp_bit4)
(define-fun let207 () Int (* let206 let81))
(define-fun let208 () Int fresh_pf3_cmp_bit3)
(define-fun let209 () Int (* let208 let85))
(define-fun let210 () Int fresh_pf2_cmp_bit2)
(define-fun let211 () Int (* let210 let89))
(define-fun let212 () Int fresh_pf1_cmp_bit1)
(define-fun let213 () Int (* let212 let93))
(define-fun let214 () Int fresh_pf0_cmp_bit0)
(define-fun let215 () Int (+ let214 let213 let211 let209 let207 let205 let203 let201 let199 let197 let195 let193 let191 let189 let187 let185 let183 let181 let179 let177 let175 let173 let171))
(define-fun let216 () Bool (= (mod (- let215 let169) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let217 () Int (* let172 let172))
(define-fun let218 () Bool (= (mod (- let217 let172) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let219 () Int (* let174 let174))
(define-fun let220 () Bool (= (mod (- let219 let174) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let221 () Int (* let176 let176))
(define-fun let222 () Bool (= (mod (- let221 let176) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let223 () Int (* let178 let178))
(define-fun let224 () Bool (= (mod (- let223 let178) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let225 () Int (* let180 let180))
(define-fun let226 () Bool (= (mod (- let225 let180) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let227 () Int (* let182 let182))
(define-fun let228 () Bool (= (mod (- let227 let182) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let229 () Int (* let184 let184))
(define-fun let230 () Bool (= (mod (- let229 let184) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let231 () Int (* let186 let186))
(define-fun let232 () Bool (= (mod (- let231 let186) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let233 () Int (* let188 let188))
(define-fun let234 () Bool (= (mod (- let233 let188) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let235 () Int (* let190 let190))
(define-fun let236 () Bool (= (mod (- let235 let190) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let237 () Int (* let192 let192))
(define-fun let238 () Bool (= (mod (- let237 let192) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let239 () Int (* let194 let194))
(define-fun let240 () Bool (= (mod (- let239 let194) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let241 () Int (* let196 let196))
(define-fun let242 () Bool (= (mod (- let241 let196) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let243 () Int (* let198 let198))
(define-fun let244 () Bool (= (mod (- let243 let198) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let245 () Int (* let200 let200))
(define-fun let246 () Bool (= (mod (- let245 let200) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let247 () Int (* let202 let202))
(define-fun let248 () Bool (= (mod (- let247 let202) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let249 () Int (* let204 let204))
(define-fun let250 () Bool (= (mod (- let249 let204) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let251 () Int (* let206 let206))
(define-fun let252 () Bool (= (mod (- let251 let206) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let253 () Int (* let208 let208))
(define-fun let254 () Bool (= (mod (- let253 let208) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let255 () Int (* let210 let210))
(define-fun let256 () Bool (= (mod (- let255 let210) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let257 () Int (* let212 let212))
(define-fun let258 () Bool (= (mod (- let257 let212) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let259 () Int (* let214 let214))
(define-fun let260 () Bool (= (mod (- let259 let214) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let261 () Bool (and let260 let258 let256 let254 let252 let250 let248 let246 let244 let242 let240 let238 let236 let234 let232 let230 let228 let226 let224 let222 let220 let218 let8 let216))
(define-fun let262 () Bool (=> let261 let9))
(define-fun let263 () Bool (not let262))
(define-fun let214!p () (Poly Int) (PConst fresh_pf0_cmp_bit0))
(define-fun let259!p () (Poly Int) (PMul let214!p let214!p))
(define-fun let212!p () (Poly Int) (PConst fresh_pf1_cmp_bit1))
(define-fun let257!p () (Poly Int) (PMul let212!p let212!p))
(define-fun let210!p () (Poly Int) (PConst fresh_pf2_cmp_bit2))
(define-fun let255!p () (Poly Int) (PMul let210!p let210!p))
(define-fun let208!p () (Poly Int) (PConst fresh_pf3_cmp_bit3))
(define-fun let253!p () (Poly Int) (PMul let208!p let208!p))
(define-fun let206!p () (Poly Int) (PConst fresh_pf4_cmp_bit4))
(define-fun let251!p () (Poly Int) (PMul let206!p let206!p))
(define-fun let204!p () (Poly Int) (PConst fresh_pf5_cmp_bit5))
(define-fun let249!p () (Poly Int) (PMul let204!p let204!p))
(define-fun let202!p () (Poly Int) (PConst fresh_pf6_cmp_bit6))
(define-fun let247!p () (Poly Int) (PMul let202!p let202!p))
(define-fun let200!p () (Poly Int) (PConst fresh_pf7_cmp_bit7))
(define-fun let245!p () (Poly Int) (PMul let200!p let200!p))
(define-fun let198!p () (Poly Int) (PConst fresh_pf8_cmp_bit8))
(define-fun let243!p () (Poly Int) (PMul let198!p let198!p))
(define-fun let196!p () (Poly Int) (PConst fresh_pf9_cmp_bit9))
(define-fun let241!p () (Poly Int) (PMul let196!p let196!p))
(define-fun let194!p () (Poly Int) (PConst fresh_pf10_cmp_bit10))
(define-fun let239!p () (Poly Int) (PMul let194!p let194!p))
(define-fun let192!p () (Poly Int) (PConst fresh_pf11_cmp_bit11))
(define-fun let237!p () (Poly Int) (PMul let192!p let192!p))
(define-fun let190!p () (Poly Int) (PConst fresh_pf12_cmp_bit12))
(define-fun let235!p () (Poly Int) (PMul let190!p let190!p))
(define-fun let188!p () (Poly Int) (PConst fresh_pf13_cmp_bit13))
(define-fun let233!p () (Poly Int) (PMul let188!p let188!p))
(define-fun let186!p () (Poly Int) (PConst fresh_pf14_cmp_bit14))
(define-fun let231!p () (Poly Int) (PMul let186!p let186!p))
(define-fun let184!p () (Poly Int) (PConst fresh_pf15_cmp_bit15))
(define-fun let229!p () (Poly Int) (PMul let184!p let184!p))
(define-fun let182!p () (Poly Int) (PConst fresh_pf16_cmp_bit16))
(define-fun let227!p () (Poly Int) (PMul let182!p let182!p))
(define-fun let180!p () (Poly Int) (PConst fresh_pf17_cmp_bit17))
(define-fun let225!p () (Poly Int) (PMul let180!p let180!p))
(define-fun let178!p () (Poly Int) (PConst fresh_pf18_cmp_bit18))
(define-fun let223!p () (Poly Int) (PMul let178!p let178!p))
(define-fun let176!p () (Poly Int) (PConst fresh_pf19_cmp_bit19))
(define-fun let221!p () (Poly Int) (PMul let176!p let176!p))
(define-fun let174!p () (Poly Int) (PConst fresh_pf20_cmp_bit20))
(define-fun let219!p () (Poly Int) (PMul let174!p let174!p))
(define-fun let172!p () (Poly Int) (PConst fresh_pf21_cmp_bit21))
(define-fun let217!p () (Poly Int) (PMul let172!p let172!p))
(define-fun let3!p () (Poly Int) (PConst fresh_pf22_cmp_bit22))
(define-fun let7!p () (Poly Int) (PMul let3!p let3!p))
(define-fun let93!p () (Poly Int) (PConst 2))
(define-fun let213!p () (Poly Int) (PMul let212!p let93!p))
(define-fun let89!p () (Poly Int) (PConst 4))
(define-fun let211!p () (Poly Int) (PMul let210!p let89!p))
(define-fun let85!p () (Poly Int) (PConst 8))
(define-fun let209!p () (Poly Int) (PMul let208!p let85!p))
(define-fun let81!p () (Poly Int) (PConst 16))
(define-fun let207!p () (Poly Int) (PMul let206!p let81!p))
(define-fun let77!p () (Poly Int) (PConst 32))
(define-fun let205!p () (Poly Int) (PMul let204!p let77!p))
(define-fun let73!p () (Poly Int) (PConst 64))
(define-fun let203!p () (Poly Int) (PMul let202!p let73!p))
(define-fun let69!p () (Poly Int) (PConst 128))
(define-fun let201!p () (Poly Int) (PMul let200!p let69!p))
(define-fun let65!p () (Poly Int) (PConst 256))
(define-fun let199!p () (Poly Int) (PMul let198!p let65!p))
(define-fun let61!p () (Poly Int) (PConst 512))
(define-fun let197!p () (Poly Int) (PMul let196!p let61!p))
(define-fun let57!p () (Poly Int) (PConst 1024))
(define-fun let195!p () (Poly Int) (PMul let194!p let57!p))
(define-fun let53!p () (Poly Int) (PConst 2048))
(define-fun let193!p () (Poly Int) (PMul let192!p let53!p))
(define-fun let49!p () (Poly Int) (PConst 4096))
(define-fun let191!p () (Poly Int) (PMul let190!p let49!p))
(define-fun let45!p () (Poly Int) (PConst 8192))
(define-fun let189!p () (Poly Int) (PMul let188!p let45!p))
(define-fun let41!p () (Poly Int) (PConst 16384))
(define-fun let187!p () (Poly Int) (PMul let186!p let41!p))
(define-fun let37!p () (Poly Int) (PConst 32768))
(define-fun let185!p () (Poly Int) (PMul let184!p let37!p))
(define-fun let33!p () (Poly Int) (PConst 65536))
(define-fun let183!p () (Poly Int) (PMul let182!p let33!p))
(define-fun let29!p () (Poly Int) (PConst 131072))
(define-fun let181!p () (Poly Int) (PMul let180!p let29!p))
(define-fun let25!p () (Poly Int) (PConst 262144))
(define-fun let179!p () (Poly Int) (PMul let178!p let25!p))
(define-fun let21!p () (Poly Int) (PConst 524288))
(define-fun let177!p () (Poly Int) (PMul let176!p let21!p))
(define-fun let17!p () (Poly Int) (PConst 1048576))
(define-fun let175!p () (Poly Int) (PMul let174!p let17!p))
(define-fun let12!p () (Poly Int) (PConst 2097152))
(define-fun let173!p () (Poly Int) (PMul let172!p let12!p))
(define-fun let170!p () (Poly Int) (PConst 4194304))
(define-fun let171!p () (Poly Int) (PMul let3!p let170!p))
(define-fun let215!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let214!p let213!p) let211!p) let209!p) let207!p) let205!p) let203!p) let201!p) let199!p) let197!p) let195!p) let193!p) let191!p) let189!p) let187!p) let185!p) let183!p) let181!p) let179!p) let177!p) let175!p) let173!p) let171!p))
(define-fun let4!p () (Poly Int) (PConst 1))
(define-fun let11!p () (Poly Int) (PConst 0))
(define-fun let167!p () (Poly Int) (PAdd (PMul (PConst sel_1) let4!p) (PMul (PSub (PConst 1) (PConst sel_1)) let11!p)))
(define-fun let164!p () (Poly Int) (PAdd (PMul (PConst sel_2) let93!p) (PMul (PSub (PConst 1) (PConst sel_2)) let11!p)))
(define-fun let161!p () (Poly Int) (PAdd (PMul (PConst sel_3) let89!p) (PMul (PSub (PConst 1) (PConst sel_3)) let11!p)))
(define-fun let158!p () (Poly Int) (PAdd (PMul (PConst sel_4) let85!p) (PMul (PSub (PConst 1) (PConst sel_4)) let11!p)))
(define-fun let155!p () (Poly Int) (PAdd (PMul (PConst sel_5) let81!p) (PMul (PSub (PConst 1) (PConst sel_5)) let11!p)))
(define-fun let152!p () (Poly Int) (PAdd (PMul (PConst sel_6) let77!p) (PMul (PSub (PConst 1) (PConst sel_6)) let11!p)))
(define-fun let149!p () (Poly Int) (PAdd (PMul (PConst sel_7) let73!p) (PMul (PSub (PConst 1) (PConst sel_7)) let11!p)))
(define-fun let146!p () (Poly Int) (PAdd (PMul (PConst sel_8) let69!p) (PMul (PSub (PConst 1) (PConst sel_8)) let11!p)))
(define-fun let143!p () (Poly Int) (PAdd (PMul (PConst sel_9) let65!p) (PMul (PSub (PConst 1) (PConst sel_9)) let11!p)))
(define-fun let140!p () (Poly Int) (PAdd (PMul (PConst sel_10) let61!p) (PMul (PSub (PConst 1) (PConst sel_10)) let11!p)))
(define-fun let137!p () (Poly Int) (PAdd (PMul (PConst sel_11) let57!p) (PMul (PSub (PConst 1) (PConst sel_11)) let11!p)))
(define-fun let134!p () (Poly Int) (PAdd (PMul (PConst sel_12) let53!p) (PMul (PSub (PConst 1) (PConst sel_12)) let11!p)))
(define-fun let131!p () (Poly Int) (PAdd (PMul (PConst sel_13) let49!p) (PMul (PSub (PConst 1) (PConst sel_13)) let11!p)))
(define-fun let128!p () (Poly Int) (PAdd (PMul (PConst sel_14) let45!p) (PMul (PSub (PConst 1) (PConst sel_14)) let11!p)))
(define-fun let125!p () (Poly Int) (PAdd (PMul (PConst sel_15) let41!p) (PMul (PSub (PConst 1) (PConst sel_15)) let11!p)))
(define-fun let122!p () (Poly Int) (PAdd (PMul (PConst sel_16) let37!p) (PMul (PSub (PConst 1) (PConst sel_16)) let11!p)))
(define-fun let119!p () (Poly Int) (PAdd (PMul (PConst sel_17) let33!p) (PMul (PSub (PConst 1) (PConst sel_17)) let11!p)))
(define-fun let116!p () (Poly Int) (PAdd (PMul (PConst sel_18) let29!p) (PMul (PSub (PConst 1) (PConst sel_18)) let11!p)))
(define-fun let113!p () (Poly Int) (PAdd (PMul (PConst sel_19) let25!p) (PMul (PSub (PConst 1) (PConst sel_19)) let11!p)))
(define-fun let110!p () (Poly Int) (PAdd (PMul (PConst sel_20) let21!p) (PMul (PSub (PConst 1) (PConst sel_20)) let11!p)))
(define-fun let107!p () (Poly Int) (PAdd (PMul (PConst sel_21) let17!p) (PMul (PSub (PConst 1) (PConst sel_21)) let11!p)))
(define-fun let104!p () (Poly Int) (PAdd (PMul (PConst sel_22) let12!p) (PMul (PSub (PConst 1) (PConst sel_22)) let11!p)))
(define-fun let168!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let167!p let164!p) let161!p) let158!p) let155!p) let152!p) let149!p) let146!p) let143!p) let140!p) let137!p) let134!p) let131!p) let128!p) let125!p) let122!p) let119!p) let116!p) let113!p) let110!p) let107!p) let104!p))
(define-fun let99!p () (Poly Int) (PAdd (PMul (PConst sel_23) let4!p) (PMul (PSub (PConst 1) (PConst sel_23)) let11!p)))
(define-fun let96!p () (Poly Int) (PAdd (PMul (PConst sel_24) let93!p) (PMul (PSub (PConst 1) (PConst sel_24)) let11!p)))
(define-fun let92!p () (Poly Int) (PAdd (PMul (PConst sel_25) let89!p) (PMul (PSub (PConst 1) (PConst sel_25)) let11!p)))
(define-fun let88!p () (Poly Int) (PAdd (PMul (PConst sel_26) let85!p) (PMul (PSub (PConst 1) (PConst sel_26)) let11!p)))
(define-fun let84!p () (Poly Int) (PAdd (PMul (PConst sel_27) let81!p) (PMul (PSub (PConst 1) (PConst sel_27)) let11!p)))
(define-fun let80!p () (Poly Int) (PAdd (PMul (PConst sel_28) let77!p) (PMul (PSub (PConst 1) (PConst sel_28)) let11!p)))
(define-fun let76!p () (Poly Int) (PAdd (PMul (PConst sel_29) let73!p) (PMul (PSub (PConst 1) (PConst sel_29)) let11!p)))
(define-fun let72!p () (Poly Int) (PAdd (PMul (PConst sel_30) let69!p) (PMul (PSub (PConst 1) (PConst sel_30)) let11!p)))
(define-fun let68!p () (Poly Int) (PAdd (PMul (PConst sel_31) let65!p) (PMul (PSub (PConst 1) (PConst sel_31)) let11!p)))
(define-fun let64!p () (Poly Int) (PAdd (PMul (PConst sel_32) let61!p) (PMul (PSub (PConst 1) (PConst sel_32)) let11!p)))
(define-fun let60!p () (Poly Int) (PAdd (PMul (PConst sel_33) let57!p) (PMul (PSub (PConst 1) (PConst sel_33)) let11!p)))
(define-fun let56!p () (Poly Int) (PAdd (PMul (PConst sel_34) let53!p) (PMul (PSub (PConst 1) (PConst sel_34)) let11!p)))
(define-fun let52!p () (Poly Int) (PAdd (PMul (PConst sel_35) let49!p) (PMul (PSub (PConst 1) (PConst sel_35)) let11!p)))
(define-fun let48!p () (Poly Int) (PAdd (PMul (PConst sel_36) let45!p) (PMul (PSub (PConst 1) (PConst sel_36)) let11!p)))
(define-fun let44!p () (Poly Int) (PAdd (PMul (PConst sel_37) let41!p) (PMul (PSub (PConst 1) (PConst sel_37)) let11!p)))
(define-fun let40!p () (Poly Int) (PAdd (PMul (PConst sel_38) let37!p) (PMul (PSub (PConst 1) (PConst sel_38)) let11!p)))
(define-fun let36!p () (Poly Int) (PAdd (PMul (PConst sel_39) let33!p) (PMul (PSub (PConst 1) (PConst sel_39)) let11!p)))
(define-fun let32!p () (Poly Int) (PAdd (PMul (PConst sel_40) let29!p) (PMul (PSub (PConst 1) (PConst sel_40)) let11!p)))
(define-fun let28!p () (Poly Int) (PAdd (PMul (PConst sel_41) let25!p) (PMul (PSub (PConst 1) (PConst sel_41)) let11!p)))
(define-fun let24!p () (Poly Int) (PAdd (PMul (PConst sel_42) let21!p) (PMul (PSub (PConst 1) (PConst sel_42)) let11!p)))
(define-fun let20!p () (Poly Int) (PAdd (PMul (PConst sel_43) let17!p) (PMul (PSub (PConst 1) (PConst sel_43)) let11!p)))
(define-fun let16!p () (Poly Int) (PAdd (PMul (PConst sel_44) let12!p) (PMul (PSub (PConst 1) (PConst sel_44)) let11!p)))
(define-fun let100!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let99!p let96!p) let92!p) let88!p) let84!p) let80!p) let76!p) let72!p) let68!p) let64!p) let60!p) let56!p) let52!p) let48!p) let44!p) let40!p) let36!p) let32!p) let28!p) let24!p) let20!p) let16!p))
(define-fun let101!p () (Poly Int) (PNeg let100!p))
(define-fun let10!p () (Poly Int) (PConst 4194303))
(define-fun let169!p () (Poly Int) (PAdd (PAdd let168!p let101!p) let10!p))
; native part
(assert (>= fresh_pf22_cmp_bit22 0)) ; native 0
(assert (< fresh_pf22_cmp_bit22 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf21_cmp_bit21 0)) ; native 2
(assert (< fresh_pf21_cmp_bit21 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf20_cmp_bit20 0)) ; native 4
(assert (< fresh_pf20_cmp_bit20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf19_cmp_bit19 0)) ; native 6
(assert (< fresh_pf19_cmp_bit19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf18_cmp_bit18 0)) ; native 8
(assert (< fresh_pf18_cmp_bit18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf17_cmp_bit17 0)) ; native 10
(assert (< fresh_pf17_cmp_bit17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf16_cmp_bit16 0)) ; native 12
(assert (< fresh_pf16_cmp_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf15_cmp_bit15 0)) ; native 14
(assert (< fresh_pf15_cmp_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf14_cmp_bit14 0)) ; native 16
(assert (< fresh_pf14_cmp_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf13_cmp_bit13 0)) ; native 18
(assert (< fresh_pf13_cmp_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf12_cmp_bit12 0)) ; native 20
(assert (< fresh_pf12_cmp_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf11_cmp_bit11 0)) ; native 22
(assert (< fresh_pf11_cmp_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf10_cmp_bit10 0)) ; native 24
(assert (< fresh_pf10_cmp_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf9_cmp_bit9 0)) ; native 26
(assert (< fresh_pf9_cmp_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf8_cmp_bit8 0)) ; native 28
(assert (< fresh_pf8_cmp_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf7_cmp_bit7 0)) ; native 30
(assert (< fresh_pf7_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf6_cmp_bit6 0)) ; native 32
(assert (< fresh_pf6_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf5_cmp_bit5 0)) ; native 34
(assert (< fresh_pf5_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf4_cmp_bit4 0)) ; native 36
(assert (< fresh_pf4_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf3_cmp_bit3 0)) ; native 38
(assert (< fresh_pf3_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= fresh_pf2_cmp_bit2 0)) ; native 40
(assert (< fresh_pf2_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= fresh_pf1_cmp_bit1 0)) ; native 42
(assert (< fresh_pf1_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= fresh_pf0_cmp_bit0 0)) ; native 44
(assert (< fresh_pf0_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert let260) ; native 46
(assert let258) ; native 47
(assert let256) ; native 48
(assert let254) ; native 49
(assert let252) ; native 50
(assert let250) ; native 51
(assert let248) ; native 52
(assert let246) ; native 53
(assert let244) ; native 54
(assert let242) ; native 55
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
(assert let8) ; native 68
(assert let216) ; native 69
(assert (not let9)) ; native 70
; selector definitions
(assert (= sel_1 (ite let166 1 0))) ; def sel_1
(assert (= sel_2 (ite let163 1 0))) ; def sel_2
(assert (= sel_3 (ite let160 1 0))) ; def sel_3
(assert (= sel_4 (ite let157 1 0))) ; def sel_4
(assert (= sel_5 (ite let154 1 0))) ; def sel_5
(assert (= sel_6 (ite let151 1 0))) ; def sel_6
(assert (= sel_7 (ite let148 1 0))) ; def sel_7
(assert (= sel_8 (ite let145 1 0))) ; def sel_8
(assert (= sel_9 (ite let142 1 0))) ; def sel_9
(assert (= sel_10 (ite let139 1 0))) ; def sel_10
(assert (= sel_11 (ite let136 1 0))) ; def sel_11
(assert (= sel_12 (ite let133 1 0))) ; def sel_12
(assert (= sel_13 (ite let130 1 0))) ; def sel_13
(assert (= sel_14 (ite let127 1 0))) ; def sel_14
(assert (= sel_15 (ite let124 1 0))) ; def sel_15
(assert (= sel_16 (ite let121 1 0))) ; def sel_16
(assert (= sel_17 (ite let118 1 0))) ; def sel_17
(assert (= sel_18 (ite let115 1 0))) ; def sel_18
(assert (= sel_19 (ite let112 1 0))) ; def sel_19
(assert (= sel_20 (ite let109 1 0))) ; def sel_20
(assert (= sel_21 (ite let106 1 0))) ; def sel_21
(assert (= sel_22 (ite let103 1 0))) ; def sel_22
(assert (= sel_23 (ite let98 1 0))) ; def sel_23
(assert (= sel_24 (ite let95 1 0))) ; def sel_24
(assert (= sel_25 (ite let91 1 0))) ; def sel_25
(assert (= sel_26 (ite let87 1 0))) ; def sel_26
(assert (= sel_27 (ite let83 1 0))) ; def sel_27
(assert (= sel_28 (ite let79 1 0))) ; def sel_28
(assert (= sel_29 (ite let75 1 0))) ; def sel_29
(assert (= sel_30 (ite let71 1 0))) ; def sel_30
(assert (= sel_31 (ite let67 1 0))) ; def sel_31
(assert (= sel_32 (ite let63 1 0))) ; def sel_32
(assert (= sel_33 (ite let59 1 0))) ; def sel_33
(assert (= sel_34 (ite let55 1 0))) ; def sel_34
(assert (= sel_35 (ite let51 1 0))) ; def sel_35
(assert (= sel_36 (ite let47 1 0))) ; def sel_36
(assert (= sel_37 (ite let43 1 0))) ; def sel_37
(assert (= sel_38 (ite let39 1 0))) ; def sel_38
(assert (= sel_39 (ite let35 1 0))) ; def sel_39
(assert (= sel_40 (ite let31 1 0))) ; def sel_40
(assert (= sel_41 (ite let27 1 0))) ; def sel_41
(assert (= sel_42 (ite let23 1 0))) ; def sel_42
(assert (= sel_43 (ite let19 1 0))) ; def sel_43
(assert (= sel_44 (ite let15 1 0))) ; def sel_44
; algebraic part
(assert (eqmodP1 let259!p let214!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 46
(assert (eqmodP1 let257!p let212!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 47
(assert (eqmodP1 let255!p let210!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 48
(assert (eqmodP1 let253!p let208!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 49
(assert (eqmodP1 let251!p let206!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 50
(assert (eqmodP1 let249!p let204!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 51
(assert (eqmodP1 let247!p let202!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 52
(assert (eqmodP1 let245!p let200!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 53
(assert (eqmodP1 let243!p let198!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 54
(assert (eqmodP1 let241!p let196!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 55
(assert (eqmodP1 let239!p let194!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 56
(assert (eqmodP1 let237!p let192!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 57
(assert (eqmodP1 let235!p let190!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 58
(assert (eqmodP1 let233!p let188!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 59
(assert (eqmodP1 let231!p let186!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 60
(assert (eqmodP1 let229!p let184!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 61
(assert (eqmodP1 let227!p let182!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 62
(assert (eqmodP1 let225!p let180!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 63
(assert (eqmodP1 let223!p let178!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 64
(assert (eqmodP1 let221!p let176!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 65
(assert (eqmodP1 let219!p let174!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 66
(assert (eqmodP1 let217!p let172!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 67
(assert (eqmodP1 let7!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 68
(assert (eqmodP1 let215!p let169!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 69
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
