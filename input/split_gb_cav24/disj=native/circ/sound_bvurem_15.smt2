; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvurem_15.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 53/53/53/53 disj 0/0/0/0 neg 1/0/1/0 other 100/0/100/0; selectors 30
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
(declare-fun fresh_pf31_div_r_bit14 () Int)
(declare-fun b () (_ BitVec 15))
(declare-fun a () (_ BitVec 15))
(declare-fun fresh_pf30_div_r_bit13 () Int)
(declare-fun fresh_pf29_div_r_bit12 () Int)
(declare-fun fresh_pf28_div_r_bit11 () Int)
(declare-fun fresh_pf27_div_r_bit10 () Int)
(declare-fun fresh_pf26_div_r_bit9 () Int)
(declare-fun fresh_pf25_div_r_bit8 () Int)
(declare-fun fresh_pf24_div_r_bit7 () Int)
(declare-fun fresh_pf23_div_r_bit6 () Int)
(declare-fun fresh_pf22_div_r_bit5 () Int)
(declare-fun fresh_pf21_div_r_bit4 () Int)
(declare-fun fresh_pf20_div_r_bit3 () Int)
(declare-fun fresh_pf19_div_r_bit2 () Int)
(declare-fun fresh_pf18_div_r_bit1 () Int)
(declare-fun fresh_pf17_div_r_bit0 () Int)
(declare-fun fresh_pf49_cmp_bit15 () Int)
(declare-fun fresh_pf33_is_zero () Int)
(declare-fun fresh_pf1_div_r () Int)
(declare-fun fresh_pf48_cmp_bit14 () Int)
(declare-fun fresh_pf47_cmp_bit13 () Int)
(declare-fun fresh_pf46_cmp_bit12 () Int)
(declare-fun fresh_pf45_cmp_bit11 () Int)
(declare-fun fresh_pf44_cmp_bit10 () Int)
(declare-fun fresh_pf43_cmp_bit9 () Int)
(declare-fun fresh_pf42_cmp_bit8 () Int)
(declare-fun fresh_pf41_cmp_bit7 () Int)
(declare-fun fresh_pf40_cmp_bit6 () Int)
(declare-fun fresh_pf39_cmp_bit5 () Int)
(declare-fun fresh_pf38_cmp_bit4 () Int)
(declare-fun fresh_pf37_cmp_bit3 () Int)
(declare-fun fresh_pf36_cmp_bit2 () Int)
(declare-fun fresh_pf35_cmp_bit1 () Int)
(declare-fun fresh_pf34_cmp_bit0 () Int)
(declare-fun fresh_pf0_div_q () Int)
(declare-fun fresh_pf32_is_zero_inv () Int)
(declare-fun fresh_pf16_div_q_bit14 () Int)
(declare-fun fresh_pf15_div_q_bit13 () Int)
(declare-fun fresh_pf14_div_q_bit12 () Int)
(declare-fun fresh_pf13_div_q_bit11 () Int)
(declare-fun fresh_pf12_div_q_bit10 () Int)
(declare-fun fresh_pf11_div_q_bit9 () Int)
(declare-fun fresh_pf10_div_q_bit8 () Int)
(declare-fun fresh_pf9_div_q_bit7 () Int)
(declare-fun fresh_pf8_div_q_bit6 () Int)
(declare-fun fresh_pf7_div_q_bit5 () Int)
(declare-fun fresh_pf6_div_q_bit4 () Int)
(declare-fun fresh_pf5_div_q_bit3 () Int)
(declare-fun fresh_pf4_div_q_bit2 () Int)
(declare-fun fresh_pf3_div_q_bit1 () Int)
(declare-fun fresh_pf2_div_q_bit0 () Int)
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
(define-fun let0 () Int fresh_pf31_div_r_bit14)
(define-fun let1 () Int 0)
(define-fun let2 () Int 1)
(define-fun let3 () (_ BitVec 1) #b1)
(define-fun let4 () (_ BitVec 15) b)
(define-fun let5 () (_ BitVec 15) a)
(define-fun let6 () (_ BitVec 15) (bvurem let5 let4))
(define-fun let7 () (_ BitVec 1) ((_ extract 14 14) let6))
(define-fun let8 () Bool (= let7 let3))
(define-fun let9 () Int (ite let8 let2 let1))
(define-fun let10 () Bool (= (mod (- let9 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let11 () Int fresh_pf30_div_r_bit13)
(define-fun let12 () (_ BitVec 1) ((_ extract 13 13) let6))
(define-fun let13 () Bool (= let12 let3))
(define-fun let14 () Int (ite let13 let2 let1))
(define-fun let15 () Bool (= (mod (- let14 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Int fresh_pf29_div_r_bit12)
(define-fun let17 () (_ BitVec 1) ((_ extract 12 12) let6))
(define-fun let18 () Bool (= let17 let3))
(define-fun let19 () Int (ite let18 let2 let1))
(define-fun let20 () Bool (= (mod (- let19 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int fresh_pf28_div_r_bit11)
(define-fun let22 () (_ BitVec 1) ((_ extract 11 11) let6))
(define-fun let23 () Bool (= let22 let3))
(define-fun let24 () Int (ite let23 let2 let1))
(define-fun let25 () Bool (= (mod (- let24 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Int fresh_pf27_div_r_bit10)
(define-fun let27 () (_ BitVec 1) ((_ extract 10 10) let6))
(define-fun let28 () Bool (= let27 let3))
(define-fun let29 () Int (ite let28 let2 let1))
(define-fun let30 () Bool (= (mod (- let29 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Int fresh_pf26_div_r_bit9)
(define-fun let32 () (_ BitVec 1) ((_ extract 9 9) let6))
(define-fun let33 () Bool (= let32 let3))
(define-fun let34 () Int (ite let33 let2 let1))
(define-fun let35 () Bool (= (mod (- let34 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let36 () Int fresh_pf25_div_r_bit8)
(define-fun let37 () (_ BitVec 1) ((_ extract 8 8) let6))
(define-fun let38 () Bool (= let37 let3))
(define-fun let39 () Int (ite let38 let2 let1))
(define-fun let40 () Bool (= (mod (- let39 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Int fresh_pf24_div_r_bit7)
(define-fun let42 () (_ BitVec 1) ((_ extract 7 7) let6))
(define-fun let43 () Bool (= let42 let3))
(define-fun let44 () Int (ite let43 let2 let1))
(define-fun let45 () Bool (= (mod (- let44 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Int fresh_pf23_div_r_bit6)
(define-fun let47 () (_ BitVec 1) ((_ extract 6 6) let6))
(define-fun let48 () Bool (= let47 let3))
(define-fun let49 () Int (ite let48 let2 let1))
(define-fun let50 () Bool (= (mod (- let49 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let51 () Int fresh_pf22_div_r_bit5)
(define-fun let52 () (_ BitVec 1) ((_ extract 5 5) let6))
(define-fun let53 () Bool (= let52 let3))
(define-fun let54 () Int (ite let53 let2 let1))
(define-fun let55 () Bool (= (mod (- let54 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let56 () Int fresh_pf21_div_r_bit4)
(define-fun let57 () (_ BitVec 1) ((_ extract 4 4) let6))
(define-fun let58 () Bool (= let57 let3))
(define-fun let59 () Int (ite let58 let2 let1))
(define-fun let60 () Bool (= (mod (- let59 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let61 () Int fresh_pf20_div_r_bit3)
(define-fun let62 () (_ BitVec 1) ((_ extract 3 3) let6))
(define-fun let63 () Bool (= let62 let3))
(define-fun let64 () Int (ite let63 let2 let1))
(define-fun let65 () Bool (= (mod (- let64 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let66 () Int fresh_pf19_div_r_bit2)
(define-fun let67 () (_ BitVec 1) ((_ extract 2 2) let6))
(define-fun let68 () Bool (= let67 let3))
(define-fun let69 () Int (ite let68 let2 let1))
(define-fun let70 () Bool (= (mod (- let69 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let71 () Int fresh_pf18_div_r_bit1)
(define-fun let72 () (_ BitVec 1) ((_ extract 1 1) let6))
(define-fun let73 () Bool (= let72 let3))
(define-fun let74 () Int (ite let73 let2 let1))
(define-fun let75 () Bool (= (mod (- let74 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let76 () Int fresh_pf17_div_r_bit0)
(define-fun let77 () (_ BitVec 1) ((_ extract 0 0) let6))
(define-fun let78 () Bool (= let77 let3))
(define-fun let79 () Int (ite let78 let2 let1))
(define-fun let80 () Bool (= (mod (- let79 let76) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let81 () Bool (and let80 let75 let70 let65 let60 let55 let50 let45 let40 let35 let30 let25 let20 let15 let10))
(define-fun let82 () Int fresh_pf49_cmp_bit15)
(define-fun let83 () Int fresh_pf33_is_zero)
(define-fun let84 () Int (- let83))
(define-fun let85 () Int (+ let84 let2))
(define-fun let86 () Int (* let85 let82))
(define-fun let87 () Bool (= (mod (- let86 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let88 () Int 32768)
(define-fun let89 () Int 16384)
(define-fun let90 () (_ BitVec 1) ((_ extract 14 14) let4))
(define-fun let91 () Bool (= let90 let3))
(define-fun let92 () Int (ite let91 let89 let1))
(define-fun let93 () Int 8192)
(define-fun let94 () (_ BitVec 1) ((_ extract 13 13) let4))
(define-fun let95 () Bool (= let94 let3))
(define-fun let96 () Int (ite let95 let93 let1))
(define-fun let97 () Int 4096)
(define-fun let98 () (_ BitVec 1) ((_ extract 12 12) let4))
(define-fun let99 () Bool (= let98 let3))
(define-fun let100 () Int (ite let99 let97 let1))
(define-fun let101 () Int 2048)
(define-fun let102 () (_ BitVec 1) ((_ extract 11 11) let4))
(define-fun let103 () Bool (= let102 let3))
(define-fun let104 () Int (ite let103 let101 let1))
(define-fun let105 () Int 1024)
(define-fun let106 () (_ BitVec 1) ((_ extract 10 10) let4))
(define-fun let107 () Bool (= let106 let3))
(define-fun let108 () Int (ite let107 let105 let1))
(define-fun let109 () Int 512)
(define-fun let110 () (_ BitVec 1) ((_ extract 9 9) let4))
(define-fun let111 () Bool (= let110 let3))
(define-fun let112 () Int (ite let111 let109 let1))
(define-fun let113 () Int 256)
(define-fun let114 () (_ BitVec 1) ((_ extract 8 8) let4))
(define-fun let115 () Bool (= let114 let3))
(define-fun let116 () Int (ite let115 let113 let1))
(define-fun let117 () Int 128)
(define-fun let118 () (_ BitVec 1) ((_ extract 7 7) let4))
(define-fun let119 () Bool (= let118 let3))
(define-fun let120 () Int (ite let119 let117 let1))
(define-fun let121 () Int 64)
(define-fun let122 () (_ BitVec 1) ((_ extract 6 6) let4))
(define-fun let123 () Bool (= let122 let3))
(define-fun let124 () Int (ite let123 let121 let1))
(define-fun let125 () Int 32)
(define-fun let126 () (_ BitVec 1) ((_ extract 5 5) let4))
(define-fun let127 () Bool (= let126 let3))
(define-fun let128 () Int (ite let127 let125 let1))
(define-fun let129 () Int 16)
(define-fun let130 () (_ BitVec 1) ((_ extract 4 4) let4))
(define-fun let131 () Bool (= let130 let3))
(define-fun let132 () Int (ite let131 let129 let1))
(define-fun let133 () Int 8)
(define-fun let134 () (_ BitVec 1) ((_ extract 3 3) let4))
(define-fun let135 () Bool (= let134 let3))
(define-fun let136 () Int (ite let135 let133 let1))
(define-fun let137 () Int 4)
(define-fun let138 () (_ BitVec 1) ((_ extract 2 2) let4))
(define-fun let139 () Bool (= let138 let3))
(define-fun let140 () Int (ite let139 let137 let1))
(define-fun let141 () Int 2)
(define-fun let142 () (_ BitVec 1) ((_ extract 1 1) let4))
(define-fun let143 () Bool (= let142 let3))
(define-fun let144 () Int (ite let143 let141 let1))
(define-fun let145 () (_ BitVec 1) ((_ extract 0 0) let4))
(define-fun let146 () Bool (= let145 let3))
(define-fun let147 () Int (ite let146 let2 let1))
(define-fun let148 () Int (+ let147 let144 let140 let136 let132 let128 let124 let120 let116 let112 let108 let104 let100 let96 let92))
(define-fun let149 () Int (- let148))
(define-fun let150 () Int fresh_pf1_div_r)
(define-fun let151 () Int (+ let150 let149 let88))
(define-fun let152 () Int (* let82 let88))
(define-fun let153 () Int fresh_pf48_cmp_bit14)
(define-fun let154 () Int (* let153 let89))
(define-fun let155 () Int fresh_pf47_cmp_bit13)
(define-fun let156 () Int (* let155 let93))
(define-fun let157 () Int fresh_pf46_cmp_bit12)
(define-fun let158 () Int (* let157 let97))
(define-fun let159 () Int fresh_pf45_cmp_bit11)
(define-fun let160 () Int (* let159 let101))
(define-fun let161 () Int fresh_pf44_cmp_bit10)
(define-fun let162 () Int (* let161 let105))
(define-fun let163 () Int fresh_pf43_cmp_bit9)
(define-fun let164 () Int (* let163 let109))
(define-fun let165 () Int fresh_pf42_cmp_bit8)
(define-fun let166 () Int (* let165 let113))
(define-fun let167 () Int fresh_pf41_cmp_bit7)
(define-fun let168 () Int (* let167 let117))
(define-fun let169 () Int fresh_pf40_cmp_bit6)
(define-fun let170 () Int (* let169 let121))
(define-fun let171 () Int fresh_pf39_cmp_bit5)
(define-fun let172 () Int (* let171 let125))
(define-fun let173 () Int fresh_pf38_cmp_bit4)
(define-fun let174 () Int (* let173 let129))
(define-fun let175 () Int fresh_pf37_cmp_bit3)
(define-fun let176 () Int (* let175 let133))
(define-fun let177 () Int fresh_pf36_cmp_bit2)
(define-fun let178 () Int (* let177 let137))
(define-fun let179 () Int fresh_pf35_cmp_bit1)
(define-fun let180 () Int (* let179 let141))
(define-fun let181 () Int fresh_pf34_cmp_bit0)
(define-fun let182 () Int (+ let181 let180 let178 let176 let174 let172 let170 let168 let166 let164 let162 let160 let158 let156 let154 let152))
(define-fun let183 () Bool (= (mod (- let182 let151) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let184 () Int (* let82 let82))
(define-fun let185 () Bool (= (mod (- let184 let82) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let186 () Int (* let153 let153))
(define-fun let187 () Bool (= (mod (- let186 let153) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let188 () Int (* let155 let155))
(define-fun let189 () Bool (= (mod (- let188 let155) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let190 () Int (* let157 let157))
(define-fun let191 () Bool (= (mod (- let190 let157) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let192 () Int (* let159 let159))
(define-fun let193 () Bool (= (mod (- let192 let159) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let194 () Int (* let161 let161))
(define-fun let195 () Bool (= (mod (- let194 let161) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let196 () Int (* let163 let163))
(define-fun let197 () Bool (= (mod (- let196 let163) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let198 () Int (* let165 let165))
(define-fun let199 () Bool (= (mod (- let198 let165) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let200 () Int (* let167 let167))
(define-fun let201 () Bool (= (mod (- let200 let167) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let202 () Int (* let169 let169))
(define-fun let203 () Bool (= (mod (- let202 let169) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let204 () Int (* let171 let171))
(define-fun let205 () Bool (= (mod (- let204 let171) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let206 () Int (* let173 let173))
(define-fun let207 () Bool (= (mod (- let206 let173) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let208 () Int (* let175 let175))
(define-fun let209 () Bool (= (mod (- let208 let175) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let210 () Int (* let177 let177))
(define-fun let211 () Bool (= (mod (- let210 let177) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let212 () Int (* let179 let179))
(define-fun let213 () Bool (= (mod (- let212 let179) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let214 () Int (* let181 let181))
(define-fun let215 () Bool (= (mod (- let214 let181) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let216 () Int 52435875175126190479447740508185965837690552500527637822603658699938581151746)
(define-fun let217 () Int fresh_pf0_div_q)
(define-fun let218 () Int (+ let217 let216))
(define-fun let219 () Int (* let83 let218))
(define-fun let220 () Bool (= (mod (- let219 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let221 () Int fresh_pf32_is_zero_inv)
(define-fun let222 () Int (* let221 let218))
(define-fun let223 () Bool (= (mod (- let222 let85) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let224 () Int (- let150))
(define-fun let225 () (_ BitVec 1) ((_ extract 14 14) let5))
(define-fun let226 () Bool (= let225 let3))
(define-fun let227 () Int (ite let226 let89 let1))
(define-fun let228 () (_ BitVec 1) ((_ extract 13 13) let5))
(define-fun let229 () Bool (= let228 let3))
(define-fun let230 () Int (ite let229 let93 let1))
(define-fun let231 () (_ BitVec 1) ((_ extract 12 12) let5))
(define-fun let232 () Bool (= let231 let3))
(define-fun let233 () Int (ite let232 let97 let1))
(define-fun let234 () (_ BitVec 1) ((_ extract 11 11) let5))
(define-fun let235 () Bool (= let234 let3))
(define-fun let236 () Int (ite let235 let101 let1))
(define-fun let237 () (_ BitVec 1) ((_ extract 10 10) let5))
(define-fun let238 () Bool (= let237 let3))
(define-fun let239 () Int (ite let238 let105 let1))
(define-fun let240 () (_ BitVec 1) ((_ extract 9 9) let5))
(define-fun let241 () Bool (= let240 let3))
(define-fun let242 () Int (ite let241 let109 let1))
(define-fun let243 () (_ BitVec 1) ((_ extract 8 8) let5))
(define-fun let244 () Bool (= let243 let3))
(define-fun let245 () Int (ite let244 let113 let1))
(define-fun let246 () (_ BitVec 1) ((_ extract 7 7) let5))
(define-fun let247 () Bool (= let246 let3))
(define-fun let248 () Int (ite let247 let117 let1))
(define-fun let249 () (_ BitVec 1) ((_ extract 6 6) let5))
(define-fun let250 () Bool (= let249 let3))
(define-fun let251 () Int (ite let250 let121 let1))
(define-fun let252 () (_ BitVec 1) ((_ extract 5 5) let5))
(define-fun let253 () Bool (= let252 let3))
(define-fun let254 () Int (ite let253 let125 let1))
(define-fun let255 () (_ BitVec 1) ((_ extract 4 4) let5))
(define-fun let256 () Bool (= let255 let3))
(define-fun let257 () Int (ite let256 let129 let1))
(define-fun let258 () (_ BitVec 1) ((_ extract 3 3) let5))
(define-fun let259 () Bool (= let258 let3))
(define-fun let260 () Int (ite let259 let133 let1))
(define-fun let261 () (_ BitVec 1) ((_ extract 2 2) let5))
(define-fun let262 () Bool (= let261 let3))
(define-fun let263 () Int (ite let262 let137 let1))
(define-fun let264 () (_ BitVec 1) ((_ extract 1 1) let5))
(define-fun let265 () Bool (= let264 let3))
(define-fun let266 () Int (ite let265 let141 let1))
(define-fun let267 () (_ BitVec 1) ((_ extract 0 0) let5))
(define-fun let268 () Bool (= let267 let3))
(define-fun let269 () Int (ite let268 let2 let1))
(define-fun let270 () Int (+ let269 let266 let263 let260 let257 let254 let251 let248 let245 let242 let239 let236 let233 let230 let227))
(define-fun let271 () Int (+ let270 let224))
(define-fun let272 () Int (* let217 let148))
(define-fun let273 () Bool (= (mod (- let272 let271) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let274 () Int (* let0 let89))
(define-fun let275 () Int (* let11 let93))
(define-fun let276 () Int (* let16 let97))
(define-fun let277 () Int (* let21 let101))
(define-fun let278 () Int (* let26 let105))
(define-fun let279 () Int (* let31 let109))
(define-fun let280 () Int (* let36 let113))
(define-fun let281 () Int (* let41 let117))
(define-fun let282 () Int (* let46 let121))
(define-fun let283 () Int (* let51 let125))
(define-fun let284 () Int (* let56 let129))
(define-fun let285 () Int (* let61 let133))
(define-fun let286 () Int (* let66 let137))
(define-fun let287 () Int (* let71 let141))
(define-fun let288 () Int (+ let76 let287 let286 let285 let284 let283 let282 let281 let280 let279 let278 let277 let276 let275 let274))
(define-fun let289 () Bool (= (mod (- let288 let150) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let290 () Int (* let0 let0))
(define-fun let291 () Bool (= (mod (- let290 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let292 () Int (* let11 let11))
(define-fun let293 () Bool (= (mod (- let292 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let294 () Int (* let16 let16))
(define-fun let295 () Bool (= (mod (- let294 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let296 () Int (* let21 let21))
(define-fun let297 () Bool (= (mod (- let296 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let298 () Int (* let26 let26))
(define-fun let299 () Bool (= (mod (- let298 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let300 () Int (* let31 let31))
(define-fun let301 () Bool (= (mod (- let300 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let302 () Int (* let36 let36))
(define-fun let303 () Bool (= (mod (- let302 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let304 () Int (* let41 let41))
(define-fun let305 () Bool (= (mod (- let304 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let306 () Int (* let46 let46))
(define-fun let307 () Bool (= (mod (- let306 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let308 () Int (* let51 let51))
(define-fun let309 () Bool (= (mod (- let308 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let310 () Int (* let56 let56))
(define-fun let311 () Bool (= (mod (- let310 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let312 () Int (* let61 let61))
(define-fun let313 () Bool (= (mod (- let312 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let314 () Int (* let66 let66))
(define-fun let315 () Bool (= (mod (- let314 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let316 () Int (* let71 let71))
(define-fun let317 () Bool (= (mod (- let316 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let318 () Int (* let76 let76))
(define-fun let319 () Bool (= (mod (- let318 let76) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let320 () Int fresh_pf16_div_q_bit14)
(define-fun let321 () Int (* let320 let89))
(define-fun let322 () Int fresh_pf15_div_q_bit13)
(define-fun let323 () Int (* let322 let93))
(define-fun let324 () Int fresh_pf14_div_q_bit12)
(define-fun let325 () Int (* let324 let97))
(define-fun let326 () Int fresh_pf13_div_q_bit11)
(define-fun let327 () Int (* let326 let101))
(define-fun let328 () Int fresh_pf12_div_q_bit10)
(define-fun let329 () Int (* let328 let105))
(define-fun let330 () Int fresh_pf11_div_q_bit9)
(define-fun let331 () Int (* let330 let109))
(define-fun let332 () Int fresh_pf10_div_q_bit8)
(define-fun let333 () Int (* let332 let113))
(define-fun let334 () Int fresh_pf9_div_q_bit7)
(define-fun let335 () Int (* let334 let117))
(define-fun let336 () Int fresh_pf8_div_q_bit6)
(define-fun let337 () Int (* let336 let121))
(define-fun let338 () Int fresh_pf7_div_q_bit5)
(define-fun let339 () Int (* let338 let125))
(define-fun let340 () Int fresh_pf6_div_q_bit4)
(define-fun let341 () Int (* let340 let129))
(define-fun let342 () Int fresh_pf5_div_q_bit3)
(define-fun let343 () Int (* let342 let133))
(define-fun let344 () Int fresh_pf4_div_q_bit2)
(define-fun let345 () Int (* let344 let137))
(define-fun let346 () Int fresh_pf3_div_q_bit1)
(define-fun let347 () Int (* let346 let141))
(define-fun let348 () Int fresh_pf2_div_q_bit0)
(define-fun let349 () Int (+ let348 let347 let345 let343 let341 let339 let337 let335 let333 let331 let329 let327 let325 let323 let321))
(define-fun let350 () Bool (= (mod (- let349 let217) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let351 () Int (* let320 let320))
(define-fun let352 () Bool (= (mod (- let351 let320) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let353 () Int (* let322 let322))
(define-fun let354 () Bool (= (mod (- let353 let322) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let355 () Int (* let324 let324))
(define-fun let356 () Bool (= (mod (- let355 let324) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let357 () Int (* let326 let326))
(define-fun let358 () Bool (= (mod (- let357 let326) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let359 () Int (* let328 let328))
(define-fun let360 () Bool (= (mod (- let359 let328) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let361 () Int (* let330 let330))
(define-fun let362 () Bool (= (mod (- let361 let330) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let363 () Int (* let332 let332))
(define-fun let364 () Bool (= (mod (- let363 let332) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let365 () Int (* let334 let334))
(define-fun let366 () Bool (= (mod (- let365 let334) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let367 () Int (* let336 let336))
(define-fun let368 () Bool (= (mod (- let367 let336) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let369 () Int (* let338 let338))
(define-fun let370 () Bool (= (mod (- let369 let338) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let371 () Int (* let340 let340))
(define-fun let372 () Bool (= (mod (- let371 let340) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let373 () Int (* let342 let342))
(define-fun let374 () Bool (= (mod (- let373 let342) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let375 () Int (* let344 let344))
(define-fun let376 () Bool (= (mod (- let375 let344) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let377 () Int (* let346 let346))
(define-fun let378 () Bool (= (mod (- let377 let346) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let379 () Int (* let348 let348))
(define-fun let380 () Bool (= (mod (- let379 let348) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let381 () Bool (and let380 let378 let376 let374 let372 let370 let368 let366 let364 let362 let360 let358 let356 let354 let352 let350 let319 let317 let315 let313 let311 let309 let307 let305 let303 let301 let299 let297 let295 let293 let291 let289 let273 let223 let220 let215 let213 let211 let209 let207 let205 let203 let201 let199 let197 let195 let193 let191 let189 let187 let185 let183 let87))
(define-fun let382 () Bool (=> let381 let81))
(define-fun let383 () Bool (not let382))
(define-fun let348!p () (Poly Int) (PConst fresh_pf2_div_q_bit0))
(define-fun let379!p () (Poly Int) (PMul let348!p let348!p))
(define-fun let346!p () (Poly Int) (PConst fresh_pf3_div_q_bit1))
(define-fun let377!p () (Poly Int) (PMul let346!p let346!p))
(define-fun let344!p () (Poly Int) (PConst fresh_pf4_div_q_bit2))
(define-fun let375!p () (Poly Int) (PMul let344!p let344!p))
(define-fun let342!p () (Poly Int) (PConst fresh_pf5_div_q_bit3))
(define-fun let373!p () (Poly Int) (PMul let342!p let342!p))
(define-fun let340!p () (Poly Int) (PConst fresh_pf6_div_q_bit4))
(define-fun let371!p () (Poly Int) (PMul let340!p let340!p))
(define-fun let338!p () (Poly Int) (PConst fresh_pf7_div_q_bit5))
(define-fun let369!p () (Poly Int) (PMul let338!p let338!p))
(define-fun let336!p () (Poly Int) (PConst fresh_pf8_div_q_bit6))
(define-fun let367!p () (Poly Int) (PMul let336!p let336!p))
(define-fun let334!p () (Poly Int) (PConst fresh_pf9_div_q_bit7))
(define-fun let365!p () (Poly Int) (PMul let334!p let334!p))
(define-fun let332!p () (Poly Int) (PConst fresh_pf10_div_q_bit8))
(define-fun let363!p () (Poly Int) (PMul let332!p let332!p))
(define-fun let330!p () (Poly Int) (PConst fresh_pf11_div_q_bit9))
(define-fun let361!p () (Poly Int) (PMul let330!p let330!p))
(define-fun let328!p () (Poly Int) (PConst fresh_pf12_div_q_bit10))
(define-fun let359!p () (Poly Int) (PMul let328!p let328!p))
(define-fun let326!p () (Poly Int) (PConst fresh_pf13_div_q_bit11))
(define-fun let357!p () (Poly Int) (PMul let326!p let326!p))
(define-fun let324!p () (Poly Int) (PConst fresh_pf14_div_q_bit12))
(define-fun let355!p () (Poly Int) (PMul let324!p let324!p))
(define-fun let322!p () (Poly Int) (PConst fresh_pf15_div_q_bit13))
(define-fun let353!p () (Poly Int) (PMul let322!p let322!p))
(define-fun let320!p () (Poly Int) (PConst fresh_pf16_div_q_bit14))
(define-fun let351!p () (Poly Int) (PMul let320!p let320!p))
(define-fun let141!p () (Poly Int) (PConst 2))
(define-fun let347!p () (Poly Int) (PMul let346!p let141!p))
(define-fun let137!p () (Poly Int) (PConst 4))
(define-fun let345!p () (Poly Int) (PMul let344!p let137!p))
(define-fun let133!p () (Poly Int) (PConst 8))
(define-fun let343!p () (Poly Int) (PMul let342!p let133!p))
(define-fun let129!p () (Poly Int) (PConst 16))
(define-fun let341!p () (Poly Int) (PMul let340!p let129!p))
(define-fun let125!p () (Poly Int) (PConst 32))
(define-fun let339!p () (Poly Int) (PMul let338!p let125!p))
(define-fun let121!p () (Poly Int) (PConst 64))
(define-fun let337!p () (Poly Int) (PMul let336!p let121!p))
(define-fun let117!p () (Poly Int) (PConst 128))
(define-fun let335!p () (Poly Int) (PMul let334!p let117!p))
(define-fun let113!p () (Poly Int) (PConst 256))
(define-fun let333!p () (Poly Int) (PMul let332!p let113!p))
(define-fun let109!p () (Poly Int) (PConst 512))
(define-fun let331!p () (Poly Int) (PMul let330!p let109!p))
(define-fun let105!p () (Poly Int) (PConst 1024))
(define-fun let329!p () (Poly Int) (PMul let328!p let105!p))
(define-fun let101!p () (Poly Int) (PConst 2048))
(define-fun let327!p () (Poly Int) (PMul let326!p let101!p))
(define-fun let97!p () (Poly Int) (PConst 4096))
(define-fun let325!p () (Poly Int) (PMul let324!p let97!p))
(define-fun let93!p () (Poly Int) (PConst 8192))
(define-fun let323!p () (Poly Int) (PMul let322!p let93!p))
(define-fun let89!p () (Poly Int) (PConst 16384))
(define-fun let321!p () (Poly Int) (PMul let320!p let89!p))
(define-fun let349!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let348!p let347!p) let345!p) let343!p) let341!p) let339!p) let337!p) let335!p) let333!p) let331!p) let329!p) let327!p) let325!p) let323!p) let321!p))
(define-fun let217!p () (Poly Int) (PConst fresh_pf0_div_q))
(define-fun let76!p () (Poly Int) (PConst fresh_pf17_div_r_bit0))
(define-fun let318!p () (Poly Int) (PMul let76!p let76!p))
(define-fun let71!p () (Poly Int) (PConst fresh_pf18_div_r_bit1))
(define-fun let316!p () (Poly Int) (PMul let71!p let71!p))
(define-fun let66!p () (Poly Int) (PConst fresh_pf19_div_r_bit2))
(define-fun let314!p () (Poly Int) (PMul let66!p let66!p))
(define-fun let61!p () (Poly Int) (PConst fresh_pf20_div_r_bit3))
(define-fun let312!p () (Poly Int) (PMul let61!p let61!p))
(define-fun let56!p () (Poly Int) (PConst fresh_pf21_div_r_bit4))
(define-fun let310!p () (Poly Int) (PMul let56!p let56!p))
(define-fun let51!p () (Poly Int) (PConst fresh_pf22_div_r_bit5))
(define-fun let308!p () (Poly Int) (PMul let51!p let51!p))
(define-fun let46!p () (Poly Int) (PConst fresh_pf23_div_r_bit6))
(define-fun let306!p () (Poly Int) (PMul let46!p let46!p))
(define-fun let41!p () (Poly Int) (PConst fresh_pf24_div_r_bit7))
(define-fun let304!p () (Poly Int) (PMul let41!p let41!p))
(define-fun let36!p () (Poly Int) (PConst fresh_pf25_div_r_bit8))
(define-fun let302!p () (Poly Int) (PMul let36!p let36!p))
(define-fun let31!p () (Poly Int) (PConst fresh_pf26_div_r_bit9))
(define-fun let300!p () (Poly Int) (PMul let31!p let31!p))
(define-fun let26!p () (Poly Int) (PConst fresh_pf27_div_r_bit10))
(define-fun let298!p () (Poly Int) (PMul let26!p let26!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf28_div_r_bit11))
(define-fun let296!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf29_div_r_bit12))
(define-fun let294!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let11!p () (Poly Int) (PConst fresh_pf30_div_r_bit13))
(define-fun let292!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf31_div_r_bit14))
(define-fun let290!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let287!p () (Poly Int) (PMul let71!p let141!p))
(define-fun let286!p () (Poly Int) (PMul let66!p let137!p))
(define-fun let285!p () (Poly Int) (PMul let61!p let133!p))
(define-fun let284!p () (Poly Int) (PMul let56!p let129!p))
(define-fun let283!p () (Poly Int) (PMul let51!p let125!p))
(define-fun let282!p () (Poly Int) (PMul let46!p let121!p))
(define-fun let281!p () (Poly Int) (PMul let41!p let117!p))
(define-fun let280!p () (Poly Int) (PMul let36!p let113!p))
(define-fun let279!p () (Poly Int) (PMul let31!p let109!p))
(define-fun let278!p () (Poly Int) (PMul let26!p let105!p))
(define-fun let277!p () (Poly Int) (PMul let21!p let101!p))
(define-fun let276!p () (Poly Int) (PMul let16!p let97!p))
(define-fun let275!p () (Poly Int) (PMul let11!p let93!p))
(define-fun let274!p () (Poly Int) (PMul let0!p let89!p))
(define-fun let288!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let76!p let287!p) let286!p) let285!p) let284!p) let283!p) let282!p) let281!p) let280!p) let279!p) let278!p) let277!p) let276!p) let275!p) let274!p))
(define-fun let150!p () (Poly Int) (PConst fresh_pf1_div_r))
(define-fun let2!p () (Poly Int) (PConst 1))
(define-fun let1!p () (Poly Int) (PConst 0))
(define-fun let147!p () (Poly Int) (PAdd (PMul (PConst sel_1) let2!p) (PMul (PSub (PConst 1) (PConst sel_1)) let1!p)))
(define-fun let144!p () (Poly Int) (PAdd (PMul (PConst sel_2) let141!p) (PMul (PSub (PConst 1) (PConst sel_2)) let1!p)))
(define-fun let140!p () (Poly Int) (PAdd (PMul (PConst sel_3) let137!p) (PMul (PSub (PConst 1) (PConst sel_3)) let1!p)))
(define-fun let136!p () (Poly Int) (PAdd (PMul (PConst sel_4) let133!p) (PMul (PSub (PConst 1) (PConst sel_4)) let1!p)))
(define-fun let132!p () (Poly Int) (PAdd (PMul (PConst sel_5) let129!p) (PMul (PSub (PConst 1) (PConst sel_5)) let1!p)))
(define-fun let128!p () (Poly Int) (PAdd (PMul (PConst sel_6) let125!p) (PMul (PSub (PConst 1) (PConst sel_6)) let1!p)))
(define-fun let124!p () (Poly Int) (PAdd (PMul (PConst sel_7) let121!p) (PMul (PSub (PConst 1) (PConst sel_7)) let1!p)))
(define-fun let120!p () (Poly Int) (PAdd (PMul (PConst sel_8) let117!p) (PMul (PSub (PConst 1) (PConst sel_8)) let1!p)))
(define-fun let116!p () (Poly Int) (PAdd (PMul (PConst sel_9) let113!p) (PMul (PSub (PConst 1) (PConst sel_9)) let1!p)))
(define-fun let112!p () (Poly Int) (PAdd (PMul (PConst sel_10) let109!p) (PMul (PSub (PConst 1) (PConst sel_10)) let1!p)))
(define-fun let108!p () (Poly Int) (PAdd (PMul (PConst sel_11) let105!p) (PMul (PSub (PConst 1) (PConst sel_11)) let1!p)))
(define-fun let104!p () (Poly Int) (PAdd (PMul (PConst sel_12) let101!p) (PMul (PSub (PConst 1) (PConst sel_12)) let1!p)))
(define-fun let100!p () (Poly Int) (PAdd (PMul (PConst sel_13) let97!p) (PMul (PSub (PConst 1) (PConst sel_13)) let1!p)))
(define-fun let96!p () (Poly Int) (PAdd (PMul (PConst sel_14) let93!p) (PMul (PSub (PConst 1) (PConst sel_14)) let1!p)))
(define-fun let92!p () (Poly Int) (PAdd (PMul (PConst sel_15) let89!p) (PMul (PSub (PConst 1) (PConst sel_15)) let1!p)))
(define-fun let148!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let147!p let144!p) let140!p) let136!p) let132!p) let128!p) let124!p) let120!p) let116!p) let112!p) let108!p) let104!p) let100!p) let96!p) let92!p))
(define-fun let272!p () (Poly Int) (PMul let217!p let148!p))
(define-fun let269!p () (Poly Int) (PAdd (PMul (PConst sel_16) let2!p) (PMul (PSub (PConst 1) (PConst sel_16)) let1!p)))
(define-fun let266!p () (Poly Int) (PAdd (PMul (PConst sel_17) let141!p) (PMul (PSub (PConst 1) (PConst sel_17)) let1!p)))
(define-fun let263!p () (Poly Int) (PAdd (PMul (PConst sel_18) let137!p) (PMul (PSub (PConst 1) (PConst sel_18)) let1!p)))
(define-fun let260!p () (Poly Int) (PAdd (PMul (PConst sel_19) let133!p) (PMul (PSub (PConst 1) (PConst sel_19)) let1!p)))
(define-fun let257!p () (Poly Int) (PAdd (PMul (PConst sel_20) let129!p) (PMul (PSub (PConst 1) (PConst sel_20)) let1!p)))
(define-fun let254!p () (Poly Int) (PAdd (PMul (PConst sel_21) let125!p) (PMul (PSub (PConst 1) (PConst sel_21)) let1!p)))
(define-fun let251!p () (Poly Int) (PAdd (PMul (PConst sel_22) let121!p) (PMul (PSub (PConst 1) (PConst sel_22)) let1!p)))
(define-fun let248!p () (Poly Int) (PAdd (PMul (PConst sel_23) let117!p) (PMul (PSub (PConst 1) (PConst sel_23)) let1!p)))
(define-fun let245!p () (Poly Int) (PAdd (PMul (PConst sel_24) let113!p) (PMul (PSub (PConst 1) (PConst sel_24)) let1!p)))
(define-fun let242!p () (Poly Int) (PAdd (PMul (PConst sel_25) let109!p) (PMul (PSub (PConst 1) (PConst sel_25)) let1!p)))
(define-fun let239!p () (Poly Int) (PAdd (PMul (PConst sel_26) let105!p) (PMul (PSub (PConst 1) (PConst sel_26)) let1!p)))
(define-fun let236!p () (Poly Int) (PAdd (PMul (PConst sel_27) let101!p) (PMul (PSub (PConst 1) (PConst sel_27)) let1!p)))
(define-fun let233!p () (Poly Int) (PAdd (PMul (PConst sel_28) let97!p) (PMul (PSub (PConst 1) (PConst sel_28)) let1!p)))
(define-fun let230!p () (Poly Int) (PAdd (PMul (PConst sel_29) let93!p) (PMul (PSub (PConst 1) (PConst sel_29)) let1!p)))
(define-fun let227!p () (Poly Int) (PAdd (PMul (PConst sel_30) let89!p) (PMul (PSub (PConst 1) (PConst sel_30)) let1!p)))
(define-fun let270!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let269!p let266!p) let263!p) let260!p) let257!p) let254!p) let251!p) let248!p) let245!p) let242!p) let239!p) let236!p) let233!p) let230!p) let227!p))
(define-fun let224!p () (Poly Int) (PNeg let150!p))
(define-fun let271!p () (Poly Int) (PAdd let270!p let224!p))
(define-fun let221!p () (Poly Int) (PConst fresh_pf32_is_zero_inv))
(define-fun let216!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581151746))
(define-fun let218!p () (Poly Int) (PAdd let217!p let216!p))
(define-fun let222!p () (Poly Int) (PMul let221!p let218!p))
(define-fun let83!p () (Poly Int) (PConst fresh_pf33_is_zero))
(define-fun let84!p () (Poly Int) (PNeg let83!p))
(define-fun let85!p () (Poly Int) (PAdd let84!p let2!p))
(define-fun let219!p () (Poly Int) (PMul let83!p let218!p))
(define-fun let181!p () (Poly Int) (PConst fresh_pf34_cmp_bit0))
(define-fun let214!p () (Poly Int) (PMul let181!p let181!p))
(define-fun let179!p () (Poly Int) (PConst fresh_pf35_cmp_bit1))
(define-fun let212!p () (Poly Int) (PMul let179!p let179!p))
(define-fun let177!p () (Poly Int) (PConst fresh_pf36_cmp_bit2))
(define-fun let210!p () (Poly Int) (PMul let177!p let177!p))
(define-fun let175!p () (Poly Int) (PConst fresh_pf37_cmp_bit3))
(define-fun let208!p () (Poly Int) (PMul let175!p let175!p))
(define-fun let173!p () (Poly Int) (PConst fresh_pf38_cmp_bit4))
(define-fun let206!p () (Poly Int) (PMul let173!p let173!p))
(define-fun let171!p () (Poly Int) (PConst fresh_pf39_cmp_bit5))
(define-fun let204!p () (Poly Int) (PMul let171!p let171!p))
(define-fun let169!p () (Poly Int) (PConst fresh_pf40_cmp_bit6))
(define-fun let202!p () (Poly Int) (PMul let169!p let169!p))
(define-fun let167!p () (Poly Int) (PConst fresh_pf41_cmp_bit7))
(define-fun let200!p () (Poly Int) (PMul let167!p let167!p))
(define-fun let165!p () (Poly Int) (PConst fresh_pf42_cmp_bit8))
(define-fun let198!p () (Poly Int) (PMul let165!p let165!p))
(define-fun let163!p () (Poly Int) (PConst fresh_pf43_cmp_bit9))
(define-fun let196!p () (Poly Int) (PMul let163!p let163!p))
(define-fun let161!p () (Poly Int) (PConst fresh_pf44_cmp_bit10))
(define-fun let194!p () (Poly Int) (PMul let161!p let161!p))
(define-fun let159!p () (Poly Int) (PConst fresh_pf45_cmp_bit11))
(define-fun let192!p () (Poly Int) (PMul let159!p let159!p))
(define-fun let157!p () (Poly Int) (PConst fresh_pf46_cmp_bit12))
(define-fun let190!p () (Poly Int) (PMul let157!p let157!p))
(define-fun let155!p () (Poly Int) (PConst fresh_pf47_cmp_bit13))
(define-fun let188!p () (Poly Int) (PMul let155!p let155!p))
(define-fun let153!p () (Poly Int) (PConst fresh_pf48_cmp_bit14))
(define-fun let186!p () (Poly Int) (PMul let153!p let153!p))
(define-fun let82!p () (Poly Int) (PConst fresh_pf49_cmp_bit15))
(define-fun let184!p () (Poly Int) (PMul let82!p let82!p))
(define-fun let180!p () (Poly Int) (PMul let179!p let141!p))
(define-fun let178!p () (Poly Int) (PMul let177!p let137!p))
(define-fun let176!p () (Poly Int) (PMul let175!p let133!p))
(define-fun let174!p () (Poly Int) (PMul let173!p let129!p))
(define-fun let172!p () (Poly Int) (PMul let171!p let125!p))
(define-fun let170!p () (Poly Int) (PMul let169!p let121!p))
(define-fun let168!p () (Poly Int) (PMul let167!p let117!p))
(define-fun let166!p () (Poly Int) (PMul let165!p let113!p))
(define-fun let164!p () (Poly Int) (PMul let163!p let109!p))
(define-fun let162!p () (Poly Int) (PMul let161!p let105!p))
(define-fun let160!p () (Poly Int) (PMul let159!p let101!p))
(define-fun let158!p () (Poly Int) (PMul let157!p let97!p))
(define-fun let156!p () (Poly Int) (PMul let155!p let93!p))
(define-fun let154!p () (Poly Int) (PMul let153!p let89!p))
(define-fun let88!p () (Poly Int) (PConst 32768))
(define-fun let152!p () (Poly Int) (PMul let82!p let88!p))
(define-fun let182!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let181!p let180!p) let178!p) let176!p) let174!p) let172!p) let170!p) let168!p) let166!p) let164!p) let162!p) let160!p) let158!p) let156!p) let154!p) let152!p))
(define-fun let149!p () (Poly Int) (PNeg let148!p))
(define-fun let151!p () (Poly Int) (PAdd (PAdd let150!p let149!p) let88!p))
(define-fun let86!p () (Poly Int) (PMul let85!p let82!p))
; native part
(assert (>= fresh_pf31_div_r_bit14 0)) ; native 0
(assert (< fresh_pf31_div_r_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf30_div_r_bit13 0)) ; native 2
(assert (< fresh_pf30_div_r_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf29_div_r_bit12 0)) ; native 4
(assert (< fresh_pf29_div_r_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf28_div_r_bit11 0)) ; native 6
(assert (< fresh_pf28_div_r_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf27_div_r_bit10 0)) ; native 8
(assert (< fresh_pf27_div_r_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf26_div_r_bit9 0)) ; native 10
(assert (< fresh_pf26_div_r_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf25_div_r_bit8 0)) ; native 12
(assert (< fresh_pf25_div_r_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf24_div_r_bit7 0)) ; native 14
(assert (< fresh_pf24_div_r_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf23_div_r_bit6 0)) ; native 16
(assert (< fresh_pf23_div_r_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf22_div_r_bit5 0)) ; native 18
(assert (< fresh_pf22_div_r_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf21_div_r_bit4 0)) ; native 20
(assert (< fresh_pf21_div_r_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf20_div_r_bit3 0)) ; native 22
(assert (< fresh_pf20_div_r_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf19_div_r_bit2 0)) ; native 24
(assert (< fresh_pf19_div_r_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf18_div_r_bit1 0)) ; native 26
(assert (< fresh_pf18_div_r_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf17_div_r_bit0 0)) ; native 28
(assert (< fresh_pf17_div_r_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf49_cmp_bit15 0)) ; native 30
(assert (< fresh_pf49_cmp_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf33_is_zero 0)) ; native 32
(assert (< fresh_pf33_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf1_div_r 0)) ; native 34
(assert (< fresh_pf1_div_r 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf48_cmp_bit14 0)) ; native 36
(assert (< fresh_pf48_cmp_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf47_cmp_bit13 0)) ; native 38
(assert (< fresh_pf47_cmp_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= fresh_pf46_cmp_bit12 0)) ; native 40
(assert (< fresh_pf46_cmp_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= fresh_pf45_cmp_bit11 0)) ; native 42
(assert (< fresh_pf45_cmp_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= fresh_pf44_cmp_bit10 0)) ; native 44
(assert (< fresh_pf44_cmp_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= fresh_pf43_cmp_bit9 0)) ; native 46
(assert (< fresh_pf43_cmp_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= fresh_pf42_cmp_bit8 0)) ; native 48
(assert (< fresh_pf42_cmp_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= fresh_pf41_cmp_bit7 0)) ; native 50
(assert (< fresh_pf41_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= fresh_pf40_cmp_bit6 0)) ; native 52
(assert (< fresh_pf40_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= fresh_pf39_cmp_bit5 0)) ; native 54
(assert (< fresh_pf39_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= fresh_pf38_cmp_bit4 0)) ; native 56
(assert (< fresh_pf38_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= fresh_pf37_cmp_bit3 0)) ; native 58
(assert (< fresh_pf37_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= fresh_pf36_cmp_bit2 0)) ; native 60
(assert (< fresh_pf36_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= fresh_pf35_cmp_bit1 0)) ; native 62
(assert (< fresh_pf35_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= fresh_pf34_cmp_bit0 0)) ; native 64
(assert (< fresh_pf34_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= fresh_pf0_div_q 0)) ; native 66
(assert (< fresh_pf0_div_q 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= fresh_pf32_is_zero_inv 0)) ; native 68
(assert (< fresh_pf32_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= fresh_pf16_div_q_bit14 0)) ; native 70
(assert (< fresh_pf16_div_q_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= fresh_pf15_div_q_bit13 0)) ; native 72
(assert (< fresh_pf15_div_q_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= fresh_pf14_div_q_bit12 0)) ; native 74
(assert (< fresh_pf14_div_q_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert (>= fresh_pf13_div_q_bit11 0)) ; native 76
(assert (< fresh_pf13_div_q_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 77
(assert (>= fresh_pf12_div_q_bit10 0)) ; native 78
(assert (< fresh_pf12_div_q_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 79
(assert (>= fresh_pf11_div_q_bit9 0)) ; native 80
(assert (< fresh_pf11_div_q_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 81
(assert (>= fresh_pf10_div_q_bit8 0)) ; native 82
(assert (< fresh_pf10_div_q_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 83
(assert (>= fresh_pf9_div_q_bit7 0)) ; native 84
(assert (< fresh_pf9_div_q_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 85
(assert (>= fresh_pf8_div_q_bit6 0)) ; native 86
(assert (< fresh_pf8_div_q_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 87
(assert (>= fresh_pf7_div_q_bit5 0)) ; native 88
(assert (< fresh_pf7_div_q_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 89
(assert (>= fresh_pf6_div_q_bit4 0)) ; native 90
(assert (< fresh_pf6_div_q_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 91
(assert (>= fresh_pf5_div_q_bit3 0)) ; native 92
(assert (< fresh_pf5_div_q_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 93
(assert (>= fresh_pf4_div_q_bit2 0)) ; native 94
(assert (< fresh_pf4_div_q_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 95
(assert (>= fresh_pf3_div_q_bit1 0)) ; native 96
(assert (< fresh_pf3_div_q_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 97
(assert (>= fresh_pf2_div_q_bit0 0)) ; native 98
(assert (< fresh_pf2_div_q_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 99
(assert let380) ; native 100
(assert let378) ; native 101
(assert let376) ; native 102
(assert let374) ; native 103
(assert let372) ; native 104
(assert let370) ; native 105
(assert let368) ; native 106
(assert let366) ; native 107
(assert let364) ; native 108
(assert let362) ; native 109
(assert let360) ; native 110
(assert let358) ; native 111
(assert let356) ; native 112
(assert let354) ; native 113
(assert let352) ; native 114
(assert let350) ; native 115
(assert let319) ; native 116
(assert let317) ; native 117
(assert let315) ; native 118
(assert let313) ; native 119
(assert let311) ; native 120
(assert let309) ; native 121
(assert let307) ; native 122
(assert let305) ; native 123
(assert let303) ; native 124
(assert let301) ; native 125
(assert let299) ; native 126
(assert let297) ; native 127
(assert let295) ; native 128
(assert let293) ; native 129
(assert let291) ; native 130
(assert let289) ; native 131
(assert let273) ; native 132
(assert let223) ; native 133
(assert let220) ; native 134
(assert let215) ; native 135
(assert let213) ; native 136
(assert let211) ; native 137
(assert let209) ; native 138
(assert let207) ; native 139
(assert let205) ; native 140
(assert let203) ; native 141
(assert let201) ; native 142
(assert let199) ; native 143
(assert let197) ; native 144
(assert let195) ; native 145
(assert let193) ; native 146
(assert let191) ; native 147
(assert let189) ; native 148
(assert let187) ; native 149
(assert let185) ; native 150
(assert let183) ; native 151
(assert let87) ; native 152
(assert (not let81)) ; native 153
; selector definitions
(assert (= sel_1 (ite let146 1 0))) ; def sel_1
(assert (= sel_2 (ite let143 1 0))) ; def sel_2
(assert (= sel_3 (ite let139 1 0))) ; def sel_3
(assert (= sel_4 (ite let135 1 0))) ; def sel_4
(assert (= sel_5 (ite let131 1 0))) ; def sel_5
(assert (= sel_6 (ite let127 1 0))) ; def sel_6
(assert (= sel_7 (ite let123 1 0))) ; def sel_7
(assert (= sel_8 (ite let119 1 0))) ; def sel_8
(assert (= sel_9 (ite let115 1 0))) ; def sel_9
(assert (= sel_10 (ite let111 1 0))) ; def sel_10
(assert (= sel_11 (ite let107 1 0))) ; def sel_11
(assert (= sel_12 (ite let103 1 0))) ; def sel_12
(assert (= sel_13 (ite let99 1 0))) ; def sel_13
(assert (= sel_14 (ite let95 1 0))) ; def sel_14
(assert (= sel_15 (ite let91 1 0))) ; def sel_15
(assert (= sel_16 (ite let268 1 0))) ; def sel_16
(assert (= sel_17 (ite let265 1 0))) ; def sel_17
(assert (= sel_18 (ite let262 1 0))) ; def sel_18
(assert (= sel_19 (ite let259 1 0))) ; def sel_19
(assert (= sel_20 (ite let256 1 0))) ; def sel_20
(assert (= sel_21 (ite let253 1 0))) ; def sel_21
(assert (= sel_22 (ite let250 1 0))) ; def sel_22
(assert (= sel_23 (ite let247 1 0))) ; def sel_23
(assert (= sel_24 (ite let244 1 0))) ; def sel_24
(assert (= sel_25 (ite let241 1 0))) ; def sel_25
(assert (= sel_26 (ite let238 1 0))) ; def sel_26
(assert (= sel_27 (ite let235 1 0))) ; def sel_27
(assert (= sel_28 (ite let232 1 0))) ; def sel_28
(assert (= sel_29 (ite let229 1 0))) ; def sel_29
(assert (= sel_30 (ite let226 1 0))) ; def sel_30
; algebraic part
(assert (eqmodP1 let379!p let348!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 100
(assert (eqmodP1 let377!p let346!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 101
(assert (eqmodP1 let375!p let344!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 102
(assert (eqmodP1 let373!p let342!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 103
(assert (eqmodP1 let371!p let340!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 104
(assert (eqmodP1 let369!p let338!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 105
(assert (eqmodP1 let367!p let336!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 106
(assert (eqmodP1 let365!p let334!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 107
(assert (eqmodP1 let363!p let332!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 108
(assert (eqmodP1 let361!p let330!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 109
(assert (eqmodP1 let359!p let328!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 110
(assert (eqmodP1 let357!p let326!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 111
(assert (eqmodP1 let355!p let324!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 112
(assert (eqmodP1 let353!p let322!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 113
(assert (eqmodP1 let351!p let320!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 114
(assert (eqmodP1 let349!p let217!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 115
(assert (eqmodP1 let318!p let76!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 116
(assert (eqmodP1 let316!p let71!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 117
(assert (eqmodP1 let314!p let66!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 118
(assert (eqmodP1 let312!p let61!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 119
(assert (eqmodP1 let310!p let56!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 120
(assert (eqmodP1 let308!p let51!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 121
(assert (eqmodP1 let306!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 122
(assert (eqmodP1 let304!p let41!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 123
(assert (eqmodP1 let302!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 124
(assert (eqmodP1 let300!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 125
(assert (eqmodP1 let298!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 126
(assert (eqmodP1 let296!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 127
(assert (eqmodP1 let294!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 128
(assert (eqmodP1 let292!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 129
(assert (eqmodP1 let290!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 130
(assert (eqmodP1 let288!p let150!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 131
(assert (eqmodP1 let272!p let271!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 132
(assert (eqmodP1 let222!p let85!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 133
(assert (eqmodP1 let219!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 134
(assert (eqmodP1 let214!p let181!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 135
(assert (eqmodP1 let212!p let179!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 136
(assert (eqmodP1 let210!p let177!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 137
(assert (eqmodP1 let208!p let175!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 138
(assert (eqmodP1 let206!p let173!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 139
(assert (eqmodP1 let204!p let171!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 140
(assert (eqmodP1 let202!p let169!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 141
(assert (eqmodP1 let200!p let167!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 142
(assert (eqmodP1 let198!p let165!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 143
(assert (eqmodP1 let196!p let163!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 144
(assert (eqmodP1 let194!p let161!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 145
(assert (eqmodP1 let192!p let159!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 146
(assert (eqmodP1 let190!p let157!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 147
(assert (eqmodP1 let188!p let155!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 148
(assert (eqmodP1 let186!p let153!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 149
(assert (eqmodP1 let184!p let82!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 150
(assert (eqmodP1 let182!p let151!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 151
(assert (eqmodP1 let86!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 152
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
