; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvugt_21.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 23/23/23/23 disj 0/0/0/0 neg 1/0/1/0 other 44/0/44/0; selectors 42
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
(declare-fun b () (_ BitVec 21))
(declare-fun a () (_ BitVec 21))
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
(define-fun let0 () (_ BitVec 21) b)
(define-fun let1 () (_ BitVec 21) a)
(define-fun let2 () Bool (bvugt let1 let0))
(define-fun let3 () Int fresh_pf21_cmp_bit21)
(define-fun let4 () Int 1)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Bool (= let5 let2))
(define-fun let7 () Int (* let3 let3))
(define-fun let8 () Bool (= (mod (- let7 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Bool (and let8 let6))
(define-fun let10 () Int 2097151)
(define-fun let11 () Int 0)
(define-fun let12 () Int 1048576)
(define-fun let13 () (_ BitVec 1) #b1)
(define-fun let14 () (_ BitVec 1) ((_ extract 20 20) let0))
(define-fun let15 () Bool (= let14 let13))
(define-fun let16 () Int (ite let15 let12 let11))
(define-fun let17 () Int 524288)
(define-fun let18 () (_ BitVec 1) ((_ extract 19 19) let0))
(define-fun let19 () Bool (= let18 let13))
(define-fun let20 () Int (ite let19 let17 let11))
(define-fun let21 () Int 262144)
(define-fun let22 () (_ BitVec 1) ((_ extract 18 18) let0))
(define-fun let23 () Bool (= let22 let13))
(define-fun let24 () Int (ite let23 let21 let11))
(define-fun let25 () Int 131072)
(define-fun let26 () (_ BitVec 1) ((_ extract 17 17) let0))
(define-fun let27 () Bool (= let26 let13))
(define-fun let28 () Int (ite let27 let25 let11))
(define-fun let29 () Int 65536)
(define-fun let30 () (_ BitVec 1) ((_ extract 16 16) let0))
(define-fun let31 () Bool (= let30 let13))
(define-fun let32 () Int (ite let31 let29 let11))
(define-fun let33 () Int 32768)
(define-fun let34 () (_ BitVec 1) ((_ extract 15 15) let0))
(define-fun let35 () Bool (= let34 let13))
(define-fun let36 () Int (ite let35 let33 let11))
(define-fun let37 () Int 16384)
(define-fun let38 () (_ BitVec 1) ((_ extract 14 14) let0))
(define-fun let39 () Bool (= let38 let13))
(define-fun let40 () Int (ite let39 let37 let11))
(define-fun let41 () Int 8192)
(define-fun let42 () (_ BitVec 1) ((_ extract 13 13) let0))
(define-fun let43 () Bool (= let42 let13))
(define-fun let44 () Int (ite let43 let41 let11))
(define-fun let45 () Int 4096)
(define-fun let46 () (_ BitVec 1) ((_ extract 12 12) let0))
(define-fun let47 () Bool (= let46 let13))
(define-fun let48 () Int (ite let47 let45 let11))
(define-fun let49 () Int 2048)
(define-fun let50 () (_ BitVec 1) ((_ extract 11 11) let0))
(define-fun let51 () Bool (= let50 let13))
(define-fun let52 () Int (ite let51 let49 let11))
(define-fun let53 () Int 1024)
(define-fun let54 () (_ BitVec 1) ((_ extract 10 10) let0))
(define-fun let55 () Bool (= let54 let13))
(define-fun let56 () Int (ite let55 let53 let11))
(define-fun let57 () Int 512)
(define-fun let58 () (_ BitVec 1) ((_ extract 9 9) let0))
(define-fun let59 () Bool (= let58 let13))
(define-fun let60 () Int (ite let59 let57 let11))
(define-fun let61 () Int 256)
(define-fun let62 () (_ BitVec 1) ((_ extract 8 8) let0))
(define-fun let63 () Bool (= let62 let13))
(define-fun let64 () Int (ite let63 let61 let11))
(define-fun let65 () Int 128)
(define-fun let66 () (_ BitVec 1) ((_ extract 7 7) let0))
(define-fun let67 () Bool (= let66 let13))
(define-fun let68 () Int (ite let67 let65 let11))
(define-fun let69 () Int 64)
(define-fun let70 () (_ BitVec 1) ((_ extract 6 6) let0))
(define-fun let71 () Bool (= let70 let13))
(define-fun let72 () Int (ite let71 let69 let11))
(define-fun let73 () Int 32)
(define-fun let74 () (_ BitVec 1) ((_ extract 5 5) let0))
(define-fun let75 () Bool (= let74 let13))
(define-fun let76 () Int (ite let75 let73 let11))
(define-fun let77 () Int 16)
(define-fun let78 () (_ BitVec 1) ((_ extract 4 4) let0))
(define-fun let79 () Bool (= let78 let13))
(define-fun let80 () Int (ite let79 let77 let11))
(define-fun let81 () Int 8)
(define-fun let82 () (_ BitVec 1) ((_ extract 3 3) let0))
(define-fun let83 () Bool (= let82 let13))
(define-fun let84 () Int (ite let83 let81 let11))
(define-fun let85 () Int 4)
(define-fun let86 () (_ BitVec 1) ((_ extract 2 2) let0))
(define-fun let87 () Bool (= let86 let13))
(define-fun let88 () Int (ite let87 let85 let11))
(define-fun let89 () Int 2)
(define-fun let90 () (_ BitVec 1) ((_ extract 1 1) let0))
(define-fun let91 () Bool (= let90 let13))
(define-fun let92 () Int (ite let91 let89 let11))
(define-fun let93 () (_ BitVec 1) ((_ extract 0 0) let0))
(define-fun let94 () Bool (= let93 let13))
(define-fun let95 () Int (ite let94 let4 let11))
(define-fun let96 () Int (+ let95 let92 let88 let84 let80 let76 let72 let68 let64 let60 let56 let52 let48 let44 let40 let36 let32 let28 let24 let20 let16))
(define-fun let97 () Int (- let96))
(define-fun let98 () (_ BitVec 1) ((_ extract 20 20) let1))
(define-fun let99 () Bool (= let98 let13))
(define-fun let100 () Int (ite let99 let12 let11))
(define-fun let101 () (_ BitVec 1) ((_ extract 19 19) let1))
(define-fun let102 () Bool (= let101 let13))
(define-fun let103 () Int (ite let102 let17 let11))
(define-fun let104 () (_ BitVec 1) ((_ extract 18 18) let1))
(define-fun let105 () Bool (= let104 let13))
(define-fun let106 () Int (ite let105 let21 let11))
(define-fun let107 () (_ BitVec 1) ((_ extract 17 17) let1))
(define-fun let108 () Bool (= let107 let13))
(define-fun let109 () Int (ite let108 let25 let11))
(define-fun let110 () (_ BitVec 1) ((_ extract 16 16) let1))
(define-fun let111 () Bool (= let110 let13))
(define-fun let112 () Int (ite let111 let29 let11))
(define-fun let113 () (_ BitVec 1) ((_ extract 15 15) let1))
(define-fun let114 () Bool (= let113 let13))
(define-fun let115 () Int (ite let114 let33 let11))
(define-fun let116 () (_ BitVec 1) ((_ extract 14 14) let1))
(define-fun let117 () Bool (= let116 let13))
(define-fun let118 () Int (ite let117 let37 let11))
(define-fun let119 () (_ BitVec 1) ((_ extract 13 13) let1))
(define-fun let120 () Bool (= let119 let13))
(define-fun let121 () Int (ite let120 let41 let11))
(define-fun let122 () (_ BitVec 1) ((_ extract 12 12) let1))
(define-fun let123 () Bool (= let122 let13))
(define-fun let124 () Int (ite let123 let45 let11))
(define-fun let125 () (_ BitVec 1) ((_ extract 11 11) let1))
(define-fun let126 () Bool (= let125 let13))
(define-fun let127 () Int (ite let126 let49 let11))
(define-fun let128 () (_ BitVec 1) ((_ extract 10 10) let1))
(define-fun let129 () Bool (= let128 let13))
(define-fun let130 () Int (ite let129 let53 let11))
(define-fun let131 () (_ BitVec 1) ((_ extract 9 9) let1))
(define-fun let132 () Bool (= let131 let13))
(define-fun let133 () Int (ite let132 let57 let11))
(define-fun let134 () (_ BitVec 1) ((_ extract 8 8) let1))
(define-fun let135 () Bool (= let134 let13))
(define-fun let136 () Int (ite let135 let61 let11))
(define-fun let137 () (_ BitVec 1) ((_ extract 7 7) let1))
(define-fun let138 () Bool (= let137 let13))
(define-fun let139 () Int (ite let138 let65 let11))
(define-fun let140 () (_ BitVec 1) ((_ extract 6 6) let1))
(define-fun let141 () Bool (= let140 let13))
(define-fun let142 () Int (ite let141 let69 let11))
(define-fun let143 () (_ BitVec 1) ((_ extract 5 5) let1))
(define-fun let144 () Bool (= let143 let13))
(define-fun let145 () Int (ite let144 let73 let11))
(define-fun let146 () (_ BitVec 1) ((_ extract 4 4) let1))
(define-fun let147 () Bool (= let146 let13))
(define-fun let148 () Int (ite let147 let77 let11))
(define-fun let149 () (_ BitVec 1) ((_ extract 3 3) let1))
(define-fun let150 () Bool (= let149 let13))
(define-fun let151 () Int (ite let150 let81 let11))
(define-fun let152 () (_ BitVec 1) ((_ extract 2 2) let1))
(define-fun let153 () Bool (= let152 let13))
(define-fun let154 () Int (ite let153 let85 let11))
(define-fun let155 () (_ BitVec 1) ((_ extract 1 1) let1))
(define-fun let156 () Bool (= let155 let13))
(define-fun let157 () Int (ite let156 let89 let11))
(define-fun let158 () (_ BitVec 1) ((_ extract 0 0) let1))
(define-fun let159 () Bool (= let158 let13))
(define-fun let160 () Int (ite let159 let4 let11))
(define-fun let161 () Int (+ let160 let157 let154 let151 let148 let145 let142 let139 let136 let133 let130 let127 let124 let121 let118 let115 let112 let109 let106 let103 let100))
(define-fun let162 () Int (+ let161 let97 let10))
(define-fun let163 () Int 2097152)
(define-fun let164 () Int (* let3 let163))
(define-fun let165 () Int fresh_pf20_cmp_bit20)
(define-fun let166 () Int (* let165 let12))
(define-fun let167 () Int fresh_pf19_cmp_bit19)
(define-fun let168 () Int (* let167 let17))
(define-fun let169 () Int fresh_pf18_cmp_bit18)
(define-fun let170 () Int (* let169 let21))
(define-fun let171 () Int fresh_pf17_cmp_bit17)
(define-fun let172 () Int (* let171 let25))
(define-fun let173 () Int fresh_pf16_cmp_bit16)
(define-fun let174 () Int (* let173 let29))
(define-fun let175 () Int fresh_pf15_cmp_bit15)
(define-fun let176 () Int (* let175 let33))
(define-fun let177 () Int fresh_pf14_cmp_bit14)
(define-fun let178 () Int (* let177 let37))
(define-fun let179 () Int fresh_pf13_cmp_bit13)
(define-fun let180 () Int (* let179 let41))
(define-fun let181 () Int fresh_pf12_cmp_bit12)
(define-fun let182 () Int (* let181 let45))
(define-fun let183 () Int fresh_pf11_cmp_bit11)
(define-fun let184 () Int (* let183 let49))
(define-fun let185 () Int fresh_pf10_cmp_bit10)
(define-fun let186 () Int (* let185 let53))
(define-fun let187 () Int fresh_pf9_cmp_bit9)
(define-fun let188 () Int (* let187 let57))
(define-fun let189 () Int fresh_pf8_cmp_bit8)
(define-fun let190 () Int (* let189 let61))
(define-fun let191 () Int fresh_pf7_cmp_bit7)
(define-fun let192 () Int (* let191 let65))
(define-fun let193 () Int fresh_pf6_cmp_bit6)
(define-fun let194 () Int (* let193 let69))
(define-fun let195 () Int fresh_pf5_cmp_bit5)
(define-fun let196 () Int (* let195 let73))
(define-fun let197 () Int fresh_pf4_cmp_bit4)
(define-fun let198 () Int (* let197 let77))
(define-fun let199 () Int fresh_pf3_cmp_bit3)
(define-fun let200 () Int (* let199 let81))
(define-fun let201 () Int fresh_pf2_cmp_bit2)
(define-fun let202 () Int (* let201 let85))
(define-fun let203 () Int fresh_pf1_cmp_bit1)
(define-fun let204 () Int (* let203 let89))
(define-fun let205 () Int fresh_pf0_cmp_bit0)
(define-fun let206 () Int (+ let205 let204 let202 let200 let198 let196 let194 let192 let190 let188 let186 let184 let182 let180 let178 let176 let174 let172 let170 let168 let166 let164))
(define-fun let207 () Bool (= (mod (- let206 let162) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let208 () Int (* let165 let165))
(define-fun let209 () Bool (= (mod (- let208 let165) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let210 () Int (* let167 let167))
(define-fun let211 () Bool (= (mod (- let210 let167) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let212 () Int (* let169 let169))
(define-fun let213 () Bool (= (mod (- let212 let169) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let214 () Int (* let171 let171))
(define-fun let215 () Bool (= (mod (- let214 let171) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let216 () Int (* let173 let173))
(define-fun let217 () Bool (= (mod (- let216 let173) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let218 () Int (* let175 let175))
(define-fun let219 () Bool (= (mod (- let218 let175) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let220 () Int (* let177 let177))
(define-fun let221 () Bool (= (mod (- let220 let177) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let222 () Int (* let179 let179))
(define-fun let223 () Bool (= (mod (- let222 let179) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let224 () Int (* let181 let181))
(define-fun let225 () Bool (= (mod (- let224 let181) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let226 () Int (* let183 let183))
(define-fun let227 () Bool (= (mod (- let226 let183) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let228 () Int (* let185 let185))
(define-fun let229 () Bool (= (mod (- let228 let185) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let230 () Int (* let187 let187))
(define-fun let231 () Bool (= (mod (- let230 let187) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let232 () Int (* let189 let189))
(define-fun let233 () Bool (= (mod (- let232 let189) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let234 () Int (* let191 let191))
(define-fun let235 () Bool (= (mod (- let234 let191) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let236 () Int (* let193 let193))
(define-fun let237 () Bool (= (mod (- let236 let193) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let238 () Int (* let195 let195))
(define-fun let239 () Bool (= (mod (- let238 let195) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let240 () Int (* let197 let197))
(define-fun let241 () Bool (= (mod (- let240 let197) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let242 () Int (* let199 let199))
(define-fun let243 () Bool (= (mod (- let242 let199) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let244 () Int (* let201 let201))
(define-fun let245 () Bool (= (mod (- let244 let201) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let246 () Int (* let203 let203))
(define-fun let247 () Bool (= (mod (- let246 let203) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let248 () Int (* let205 let205))
(define-fun let249 () Bool (= (mod (- let248 let205) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let250 () Bool (and let249 let247 let245 let243 let241 let239 let237 let235 let233 let231 let229 let227 let225 let223 let221 let219 let217 let215 let213 let211 let209 let8 let207))
(define-fun let251 () Bool (=> let250 let9))
(define-fun let252 () Bool (not let251))
(define-fun let205!p () (Poly Int) (PConst fresh_pf0_cmp_bit0))
(define-fun let248!p () (Poly Int) (PMul let205!p let205!p))
(define-fun let203!p () (Poly Int) (PConst fresh_pf1_cmp_bit1))
(define-fun let246!p () (Poly Int) (PMul let203!p let203!p))
(define-fun let201!p () (Poly Int) (PConst fresh_pf2_cmp_bit2))
(define-fun let244!p () (Poly Int) (PMul let201!p let201!p))
(define-fun let199!p () (Poly Int) (PConst fresh_pf3_cmp_bit3))
(define-fun let242!p () (Poly Int) (PMul let199!p let199!p))
(define-fun let197!p () (Poly Int) (PConst fresh_pf4_cmp_bit4))
(define-fun let240!p () (Poly Int) (PMul let197!p let197!p))
(define-fun let195!p () (Poly Int) (PConst fresh_pf5_cmp_bit5))
(define-fun let238!p () (Poly Int) (PMul let195!p let195!p))
(define-fun let193!p () (Poly Int) (PConst fresh_pf6_cmp_bit6))
(define-fun let236!p () (Poly Int) (PMul let193!p let193!p))
(define-fun let191!p () (Poly Int) (PConst fresh_pf7_cmp_bit7))
(define-fun let234!p () (Poly Int) (PMul let191!p let191!p))
(define-fun let189!p () (Poly Int) (PConst fresh_pf8_cmp_bit8))
(define-fun let232!p () (Poly Int) (PMul let189!p let189!p))
(define-fun let187!p () (Poly Int) (PConst fresh_pf9_cmp_bit9))
(define-fun let230!p () (Poly Int) (PMul let187!p let187!p))
(define-fun let185!p () (Poly Int) (PConst fresh_pf10_cmp_bit10))
(define-fun let228!p () (Poly Int) (PMul let185!p let185!p))
(define-fun let183!p () (Poly Int) (PConst fresh_pf11_cmp_bit11))
(define-fun let226!p () (Poly Int) (PMul let183!p let183!p))
(define-fun let181!p () (Poly Int) (PConst fresh_pf12_cmp_bit12))
(define-fun let224!p () (Poly Int) (PMul let181!p let181!p))
(define-fun let179!p () (Poly Int) (PConst fresh_pf13_cmp_bit13))
(define-fun let222!p () (Poly Int) (PMul let179!p let179!p))
(define-fun let177!p () (Poly Int) (PConst fresh_pf14_cmp_bit14))
(define-fun let220!p () (Poly Int) (PMul let177!p let177!p))
(define-fun let175!p () (Poly Int) (PConst fresh_pf15_cmp_bit15))
(define-fun let218!p () (Poly Int) (PMul let175!p let175!p))
(define-fun let173!p () (Poly Int) (PConst fresh_pf16_cmp_bit16))
(define-fun let216!p () (Poly Int) (PMul let173!p let173!p))
(define-fun let171!p () (Poly Int) (PConst fresh_pf17_cmp_bit17))
(define-fun let214!p () (Poly Int) (PMul let171!p let171!p))
(define-fun let169!p () (Poly Int) (PConst fresh_pf18_cmp_bit18))
(define-fun let212!p () (Poly Int) (PMul let169!p let169!p))
(define-fun let167!p () (Poly Int) (PConst fresh_pf19_cmp_bit19))
(define-fun let210!p () (Poly Int) (PMul let167!p let167!p))
(define-fun let165!p () (Poly Int) (PConst fresh_pf20_cmp_bit20))
(define-fun let208!p () (Poly Int) (PMul let165!p let165!p))
(define-fun let3!p () (Poly Int) (PConst fresh_pf21_cmp_bit21))
(define-fun let7!p () (Poly Int) (PMul let3!p let3!p))
(define-fun let89!p () (Poly Int) (PConst 2))
(define-fun let204!p () (Poly Int) (PMul let203!p let89!p))
(define-fun let85!p () (Poly Int) (PConst 4))
(define-fun let202!p () (Poly Int) (PMul let201!p let85!p))
(define-fun let81!p () (Poly Int) (PConst 8))
(define-fun let200!p () (Poly Int) (PMul let199!p let81!p))
(define-fun let77!p () (Poly Int) (PConst 16))
(define-fun let198!p () (Poly Int) (PMul let197!p let77!p))
(define-fun let73!p () (Poly Int) (PConst 32))
(define-fun let196!p () (Poly Int) (PMul let195!p let73!p))
(define-fun let69!p () (Poly Int) (PConst 64))
(define-fun let194!p () (Poly Int) (PMul let193!p let69!p))
(define-fun let65!p () (Poly Int) (PConst 128))
(define-fun let192!p () (Poly Int) (PMul let191!p let65!p))
(define-fun let61!p () (Poly Int) (PConst 256))
(define-fun let190!p () (Poly Int) (PMul let189!p let61!p))
(define-fun let57!p () (Poly Int) (PConst 512))
(define-fun let188!p () (Poly Int) (PMul let187!p let57!p))
(define-fun let53!p () (Poly Int) (PConst 1024))
(define-fun let186!p () (Poly Int) (PMul let185!p let53!p))
(define-fun let49!p () (Poly Int) (PConst 2048))
(define-fun let184!p () (Poly Int) (PMul let183!p let49!p))
(define-fun let45!p () (Poly Int) (PConst 4096))
(define-fun let182!p () (Poly Int) (PMul let181!p let45!p))
(define-fun let41!p () (Poly Int) (PConst 8192))
(define-fun let180!p () (Poly Int) (PMul let179!p let41!p))
(define-fun let37!p () (Poly Int) (PConst 16384))
(define-fun let178!p () (Poly Int) (PMul let177!p let37!p))
(define-fun let33!p () (Poly Int) (PConst 32768))
(define-fun let176!p () (Poly Int) (PMul let175!p let33!p))
(define-fun let29!p () (Poly Int) (PConst 65536))
(define-fun let174!p () (Poly Int) (PMul let173!p let29!p))
(define-fun let25!p () (Poly Int) (PConst 131072))
(define-fun let172!p () (Poly Int) (PMul let171!p let25!p))
(define-fun let21!p () (Poly Int) (PConst 262144))
(define-fun let170!p () (Poly Int) (PMul let169!p let21!p))
(define-fun let17!p () (Poly Int) (PConst 524288))
(define-fun let168!p () (Poly Int) (PMul let167!p let17!p))
(define-fun let12!p () (Poly Int) (PConst 1048576))
(define-fun let166!p () (Poly Int) (PMul let165!p let12!p))
(define-fun let163!p () (Poly Int) (PConst 2097152))
(define-fun let164!p () (Poly Int) (PMul let3!p let163!p))
(define-fun let206!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let205!p let204!p) let202!p) let200!p) let198!p) let196!p) let194!p) let192!p) let190!p) let188!p) let186!p) let184!p) let182!p) let180!p) let178!p) let176!p) let174!p) let172!p) let170!p) let168!p) let166!p) let164!p))
(define-fun let4!p () (Poly Int) (PConst 1))
(define-fun let11!p () (Poly Int) (PConst 0))
(define-fun let160!p () (Poly Int) (PAdd (PMul (PConst sel_1) let4!p) (PMul (PSub (PConst 1) (PConst sel_1)) let11!p)))
(define-fun let157!p () (Poly Int) (PAdd (PMul (PConst sel_2) let89!p) (PMul (PSub (PConst 1) (PConst sel_2)) let11!p)))
(define-fun let154!p () (Poly Int) (PAdd (PMul (PConst sel_3) let85!p) (PMul (PSub (PConst 1) (PConst sel_3)) let11!p)))
(define-fun let151!p () (Poly Int) (PAdd (PMul (PConst sel_4) let81!p) (PMul (PSub (PConst 1) (PConst sel_4)) let11!p)))
(define-fun let148!p () (Poly Int) (PAdd (PMul (PConst sel_5) let77!p) (PMul (PSub (PConst 1) (PConst sel_5)) let11!p)))
(define-fun let145!p () (Poly Int) (PAdd (PMul (PConst sel_6) let73!p) (PMul (PSub (PConst 1) (PConst sel_6)) let11!p)))
(define-fun let142!p () (Poly Int) (PAdd (PMul (PConst sel_7) let69!p) (PMul (PSub (PConst 1) (PConst sel_7)) let11!p)))
(define-fun let139!p () (Poly Int) (PAdd (PMul (PConst sel_8) let65!p) (PMul (PSub (PConst 1) (PConst sel_8)) let11!p)))
(define-fun let136!p () (Poly Int) (PAdd (PMul (PConst sel_9) let61!p) (PMul (PSub (PConst 1) (PConst sel_9)) let11!p)))
(define-fun let133!p () (Poly Int) (PAdd (PMul (PConst sel_10) let57!p) (PMul (PSub (PConst 1) (PConst sel_10)) let11!p)))
(define-fun let130!p () (Poly Int) (PAdd (PMul (PConst sel_11) let53!p) (PMul (PSub (PConst 1) (PConst sel_11)) let11!p)))
(define-fun let127!p () (Poly Int) (PAdd (PMul (PConst sel_12) let49!p) (PMul (PSub (PConst 1) (PConst sel_12)) let11!p)))
(define-fun let124!p () (Poly Int) (PAdd (PMul (PConst sel_13) let45!p) (PMul (PSub (PConst 1) (PConst sel_13)) let11!p)))
(define-fun let121!p () (Poly Int) (PAdd (PMul (PConst sel_14) let41!p) (PMul (PSub (PConst 1) (PConst sel_14)) let11!p)))
(define-fun let118!p () (Poly Int) (PAdd (PMul (PConst sel_15) let37!p) (PMul (PSub (PConst 1) (PConst sel_15)) let11!p)))
(define-fun let115!p () (Poly Int) (PAdd (PMul (PConst sel_16) let33!p) (PMul (PSub (PConst 1) (PConst sel_16)) let11!p)))
(define-fun let112!p () (Poly Int) (PAdd (PMul (PConst sel_17) let29!p) (PMul (PSub (PConst 1) (PConst sel_17)) let11!p)))
(define-fun let109!p () (Poly Int) (PAdd (PMul (PConst sel_18) let25!p) (PMul (PSub (PConst 1) (PConst sel_18)) let11!p)))
(define-fun let106!p () (Poly Int) (PAdd (PMul (PConst sel_19) let21!p) (PMul (PSub (PConst 1) (PConst sel_19)) let11!p)))
(define-fun let103!p () (Poly Int) (PAdd (PMul (PConst sel_20) let17!p) (PMul (PSub (PConst 1) (PConst sel_20)) let11!p)))
(define-fun let100!p () (Poly Int) (PAdd (PMul (PConst sel_21) let12!p) (PMul (PSub (PConst 1) (PConst sel_21)) let11!p)))
(define-fun let161!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let160!p let157!p) let154!p) let151!p) let148!p) let145!p) let142!p) let139!p) let136!p) let133!p) let130!p) let127!p) let124!p) let121!p) let118!p) let115!p) let112!p) let109!p) let106!p) let103!p) let100!p))
(define-fun let95!p () (Poly Int) (PAdd (PMul (PConst sel_22) let4!p) (PMul (PSub (PConst 1) (PConst sel_22)) let11!p)))
(define-fun let92!p () (Poly Int) (PAdd (PMul (PConst sel_23) let89!p) (PMul (PSub (PConst 1) (PConst sel_23)) let11!p)))
(define-fun let88!p () (Poly Int) (PAdd (PMul (PConst sel_24) let85!p) (PMul (PSub (PConst 1) (PConst sel_24)) let11!p)))
(define-fun let84!p () (Poly Int) (PAdd (PMul (PConst sel_25) let81!p) (PMul (PSub (PConst 1) (PConst sel_25)) let11!p)))
(define-fun let80!p () (Poly Int) (PAdd (PMul (PConst sel_26) let77!p) (PMul (PSub (PConst 1) (PConst sel_26)) let11!p)))
(define-fun let76!p () (Poly Int) (PAdd (PMul (PConst sel_27) let73!p) (PMul (PSub (PConst 1) (PConst sel_27)) let11!p)))
(define-fun let72!p () (Poly Int) (PAdd (PMul (PConst sel_28) let69!p) (PMul (PSub (PConst 1) (PConst sel_28)) let11!p)))
(define-fun let68!p () (Poly Int) (PAdd (PMul (PConst sel_29) let65!p) (PMul (PSub (PConst 1) (PConst sel_29)) let11!p)))
(define-fun let64!p () (Poly Int) (PAdd (PMul (PConst sel_30) let61!p) (PMul (PSub (PConst 1) (PConst sel_30)) let11!p)))
(define-fun let60!p () (Poly Int) (PAdd (PMul (PConst sel_31) let57!p) (PMul (PSub (PConst 1) (PConst sel_31)) let11!p)))
(define-fun let56!p () (Poly Int) (PAdd (PMul (PConst sel_32) let53!p) (PMul (PSub (PConst 1) (PConst sel_32)) let11!p)))
(define-fun let52!p () (Poly Int) (PAdd (PMul (PConst sel_33) let49!p) (PMul (PSub (PConst 1) (PConst sel_33)) let11!p)))
(define-fun let48!p () (Poly Int) (PAdd (PMul (PConst sel_34) let45!p) (PMul (PSub (PConst 1) (PConst sel_34)) let11!p)))
(define-fun let44!p () (Poly Int) (PAdd (PMul (PConst sel_35) let41!p) (PMul (PSub (PConst 1) (PConst sel_35)) let11!p)))
(define-fun let40!p () (Poly Int) (PAdd (PMul (PConst sel_36) let37!p) (PMul (PSub (PConst 1) (PConst sel_36)) let11!p)))
(define-fun let36!p () (Poly Int) (PAdd (PMul (PConst sel_37) let33!p) (PMul (PSub (PConst 1) (PConst sel_37)) let11!p)))
(define-fun let32!p () (Poly Int) (PAdd (PMul (PConst sel_38) let29!p) (PMul (PSub (PConst 1) (PConst sel_38)) let11!p)))
(define-fun let28!p () (Poly Int) (PAdd (PMul (PConst sel_39) let25!p) (PMul (PSub (PConst 1) (PConst sel_39)) let11!p)))
(define-fun let24!p () (Poly Int) (PAdd (PMul (PConst sel_40) let21!p) (PMul (PSub (PConst 1) (PConst sel_40)) let11!p)))
(define-fun let20!p () (Poly Int) (PAdd (PMul (PConst sel_41) let17!p) (PMul (PSub (PConst 1) (PConst sel_41)) let11!p)))
(define-fun let16!p () (Poly Int) (PAdd (PMul (PConst sel_42) let12!p) (PMul (PSub (PConst 1) (PConst sel_42)) let11!p)))
(define-fun let96!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let95!p let92!p) let88!p) let84!p) let80!p) let76!p) let72!p) let68!p) let64!p) let60!p) let56!p) let52!p) let48!p) let44!p) let40!p) let36!p) let32!p) let28!p) let24!p) let20!p) let16!p))
(define-fun let97!p () (Poly Int) (PNeg let96!p))
(define-fun let10!p () (Poly Int) (PConst 2097151))
(define-fun let162!p () (Poly Int) (PAdd (PAdd let161!p let97!p) let10!p))
; native part
(assert (>= fresh_pf21_cmp_bit21 0)) ; native 0
(assert (< fresh_pf21_cmp_bit21 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf20_cmp_bit20 0)) ; native 2
(assert (< fresh_pf20_cmp_bit20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf19_cmp_bit19 0)) ; native 4
(assert (< fresh_pf19_cmp_bit19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf18_cmp_bit18 0)) ; native 6
(assert (< fresh_pf18_cmp_bit18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf17_cmp_bit17 0)) ; native 8
(assert (< fresh_pf17_cmp_bit17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf16_cmp_bit16 0)) ; native 10
(assert (< fresh_pf16_cmp_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf15_cmp_bit15 0)) ; native 12
(assert (< fresh_pf15_cmp_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf14_cmp_bit14 0)) ; native 14
(assert (< fresh_pf14_cmp_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf13_cmp_bit13 0)) ; native 16
(assert (< fresh_pf13_cmp_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf12_cmp_bit12 0)) ; native 18
(assert (< fresh_pf12_cmp_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf11_cmp_bit11 0)) ; native 20
(assert (< fresh_pf11_cmp_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf10_cmp_bit10 0)) ; native 22
(assert (< fresh_pf10_cmp_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf9_cmp_bit9 0)) ; native 24
(assert (< fresh_pf9_cmp_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf8_cmp_bit8 0)) ; native 26
(assert (< fresh_pf8_cmp_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf7_cmp_bit7 0)) ; native 28
(assert (< fresh_pf7_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf6_cmp_bit6 0)) ; native 30
(assert (< fresh_pf6_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf5_cmp_bit5 0)) ; native 32
(assert (< fresh_pf5_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf4_cmp_bit4 0)) ; native 34
(assert (< fresh_pf4_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf3_cmp_bit3 0)) ; native 36
(assert (< fresh_pf3_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf2_cmp_bit2 0)) ; native 38
(assert (< fresh_pf2_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= fresh_pf1_cmp_bit1 0)) ; native 40
(assert (< fresh_pf1_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= fresh_pf0_cmp_bit0 0)) ; native 42
(assert (< fresh_pf0_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert let249) ; native 44
(assert let247) ; native 45
(assert let245) ; native 46
(assert let243) ; native 47
(assert let241) ; native 48
(assert let239) ; native 49
(assert let237) ; native 50
(assert let235) ; native 51
(assert let233) ; native 52
(assert let231) ; native 53
(assert let229) ; native 54
(assert let227) ; native 55
(assert let225) ; native 56
(assert let223) ; native 57
(assert let221) ; native 58
(assert let219) ; native 59
(assert let217) ; native 60
(assert let215) ; native 61
(assert let213) ; native 62
(assert let211) ; native 63
(assert let209) ; native 64
(assert let8) ; native 65
(assert let207) ; native 66
(assert (not let9)) ; native 67
; selector definitions
(assert (= sel_1 (ite let159 1 0))) ; def sel_1
(assert (= sel_2 (ite let156 1 0))) ; def sel_2
(assert (= sel_3 (ite let153 1 0))) ; def sel_3
(assert (= sel_4 (ite let150 1 0))) ; def sel_4
(assert (= sel_5 (ite let147 1 0))) ; def sel_5
(assert (= sel_6 (ite let144 1 0))) ; def sel_6
(assert (= sel_7 (ite let141 1 0))) ; def sel_7
(assert (= sel_8 (ite let138 1 0))) ; def sel_8
(assert (= sel_9 (ite let135 1 0))) ; def sel_9
(assert (= sel_10 (ite let132 1 0))) ; def sel_10
(assert (= sel_11 (ite let129 1 0))) ; def sel_11
(assert (= sel_12 (ite let126 1 0))) ; def sel_12
(assert (= sel_13 (ite let123 1 0))) ; def sel_13
(assert (= sel_14 (ite let120 1 0))) ; def sel_14
(assert (= sel_15 (ite let117 1 0))) ; def sel_15
(assert (= sel_16 (ite let114 1 0))) ; def sel_16
(assert (= sel_17 (ite let111 1 0))) ; def sel_17
(assert (= sel_18 (ite let108 1 0))) ; def sel_18
(assert (= sel_19 (ite let105 1 0))) ; def sel_19
(assert (= sel_20 (ite let102 1 0))) ; def sel_20
(assert (= sel_21 (ite let99 1 0))) ; def sel_21
(assert (= sel_22 (ite let94 1 0))) ; def sel_22
(assert (= sel_23 (ite let91 1 0))) ; def sel_23
(assert (= sel_24 (ite let87 1 0))) ; def sel_24
(assert (= sel_25 (ite let83 1 0))) ; def sel_25
(assert (= sel_26 (ite let79 1 0))) ; def sel_26
(assert (= sel_27 (ite let75 1 0))) ; def sel_27
(assert (= sel_28 (ite let71 1 0))) ; def sel_28
(assert (= sel_29 (ite let67 1 0))) ; def sel_29
(assert (= sel_30 (ite let63 1 0))) ; def sel_30
(assert (= sel_31 (ite let59 1 0))) ; def sel_31
(assert (= sel_32 (ite let55 1 0))) ; def sel_32
(assert (= sel_33 (ite let51 1 0))) ; def sel_33
(assert (= sel_34 (ite let47 1 0))) ; def sel_34
(assert (= sel_35 (ite let43 1 0))) ; def sel_35
(assert (= sel_36 (ite let39 1 0))) ; def sel_36
(assert (= sel_37 (ite let35 1 0))) ; def sel_37
(assert (= sel_38 (ite let31 1 0))) ; def sel_38
(assert (= sel_39 (ite let27 1 0))) ; def sel_39
(assert (= sel_40 (ite let23 1 0))) ; def sel_40
(assert (= sel_41 (ite let19 1 0))) ; def sel_41
(assert (= sel_42 (ite let15 1 0))) ; def sel_42
; algebraic part
(assert (eqmodP1 let248!p let205!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 44
(assert (eqmodP1 let246!p let203!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 45
(assert (eqmodP1 let244!p let201!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 46
(assert (eqmodP1 let242!p let199!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 47
(assert (eqmodP1 let240!p let197!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 48
(assert (eqmodP1 let238!p let195!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 49
(assert (eqmodP1 let236!p let193!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 50
(assert (eqmodP1 let234!p let191!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 51
(assert (eqmodP1 let232!p let189!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 52
(assert (eqmodP1 let230!p let187!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 53
(assert (eqmodP1 let228!p let185!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 54
(assert (eqmodP1 let226!p let183!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 55
(assert (eqmodP1 let224!p let181!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 56
(assert (eqmodP1 let222!p let179!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 57
(assert (eqmodP1 let220!p let177!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 58
(assert (eqmodP1 let218!p let175!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 59
(assert (eqmodP1 let216!p let173!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 60
(assert (eqmodP1 let214!p let171!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 61
(assert (eqmodP1 let212!p let169!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 62
(assert (eqmodP1 let210!p let167!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 63
(assert (eqmodP1 let208!p let165!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 64
(assert (eqmodP1 let7!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 65
(assert (eqmodP1 let206!p let162!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 66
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
