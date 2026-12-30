; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvudiv_14.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 50/50/50/50 disj 0/0/0/0 neg 1/0/1/0 other 94/0/94/0; selectors 28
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
(declare-fun fresh_pf15_div_q_bit13 () Int)
(declare-fun b () (_ BitVec 14))
(declare-fun a () (_ BitVec 14))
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
(declare-fun fresh_pf46_cmp_bit14 () Int)
(declare-fun fresh_pf31_is_zero () Int)
(declare-fun fresh_pf1_div_r () Int)
(declare-fun fresh_pf45_cmp_bit13 () Int)
(declare-fun fresh_pf44_cmp_bit12 () Int)
(declare-fun fresh_pf43_cmp_bit11 () Int)
(declare-fun fresh_pf42_cmp_bit10 () Int)
(declare-fun fresh_pf41_cmp_bit9 () Int)
(declare-fun fresh_pf40_cmp_bit8 () Int)
(declare-fun fresh_pf39_cmp_bit7 () Int)
(declare-fun fresh_pf38_cmp_bit6 () Int)
(declare-fun fresh_pf37_cmp_bit5 () Int)
(declare-fun fresh_pf36_cmp_bit4 () Int)
(declare-fun fresh_pf35_cmp_bit3 () Int)
(declare-fun fresh_pf34_cmp_bit2 () Int)
(declare-fun fresh_pf33_cmp_bit1 () Int)
(declare-fun fresh_pf32_cmp_bit0 () Int)
(declare-fun fresh_pf0_div_q () Int)
(declare-fun fresh_pf30_is_zero_inv () Int)
(declare-fun fresh_pf29_div_r_bit13 () Int)
(declare-fun fresh_pf28_div_r_bit12 () Int)
(declare-fun fresh_pf27_div_r_bit11 () Int)
(declare-fun fresh_pf26_div_r_bit10 () Int)
(declare-fun fresh_pf25_div_r_bit9 () Int)
(declare-fun fresh_pf24_div_r_bit8 () Int)
(declare-fun fresh_pf23_div_r_bit7 () Int)
(declare-fun fresh_pf22_div_r_bit6 () Int)
(declare-fun fresh_pf21_div_r_bit5 () Int)
(declare-fun fresh_pf20_div_r_bit4 () Int)
(declare-fun fresh_pf19_div_r_bit3 () Int)
(declare-fun fresh_pf18_div_r_bit2 () Int)
(declare-fun fresh_pf17_div_r_bit1 () Int)
(declare-fun fresh_pf16_div_r_bit0 () Int)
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
(define-fun let0 () Int fresh_pf15_div_q_bit13)
(define-fun let1 () Int 0)
(define-fun let2 () Int 1)
(define-fun let3 () (_ BitVec 1) #b1)
(define-fun let4 () (_ BitVec 14) b)
(define-fun let5 () (_ BitVec 14) a)
(define-fun let6 () (_ BitVec 14) (bvudiv let5 let4))
(define-fun let7 () (_ BitVec 1) ((_ extract 13 13) let6))
(define-fun let8 () Bool (= let7 let3))
(define-fun let9 () Int (ite let8 let2 let1))
(define-fun let10 () Bool (= (mod (- let9 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let11 () Int fresh_pf14_div_q_bit12)
(define-fun let12 () (_ BitVec 1) ((_ extract 12 12) let6))
(define-fun let13 () Bool (= let12 let3))
(define-fun let14 () Int (ite let13 let2 let1))
(define-fun let15 () Bool (= (mod (- let14 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Int fresh_pf13_div_q_bit11)
(define-fun let17 () (_ BitVec 1) ((_ extract 11 11) let6))
(define-fun let18 () Bool (= let17 let3))
(define-fun let19 () Int (ite let18 let2 let1))
(define-fun let20 () Bool (= (mod (- let19 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int fresh_pf12_div_q_bit10)
(define-fun let22 () (_ BitVec 1) ((_ extract 10 10) let6))
(define-fun let23 () Bool (= let22 let3))
(define-fun let24 () Int (ite let23 let2 let1))
(define-fun let25 () Bool (= (mod (- let24 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Int fresh_pf11_div_q_bit9)
(define-fun let27 () (_ BitVec 1) ((_ extract 9 9) let6))
(define-fun let28 () Bool (= let27 let3))
(define-fun let29 () Int (ite let28 let2 let1))
(define-fun let30 () Bool (= (mod (- let29 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Int fresh_pf10_div_q_bit8)
(define-fun let32 () (_ BitVec 1) ((_ extract 8 8) let6))
(define-fun let33 () Bool (= let32 let3))
(define-fun let34 () Int (ite let33 let2 let1))
(define-fun let35 () Bool (= (mod (- let34 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let36 () Int fresh_pf9_div_q_bit7)
(define-fun let37 () (_ BitVec 1) ((_ extract 7 7) let6))
(define-fun let38 () Bool (= let37 let3))
(define-fun let39 () Int (ite let38 let2 let1))
(define-fun let40 () Bool (= (mod (- let39 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Int fresh_pf8_div_q_bit6)
(define-fun let42 () (_ BitVec 1) ((_ extract 6 6) let6))
(define-fun let43 () Bool (= let42 let3))
(define-fun let44 () Int (ite let43 let2 let1))
(define-fun let45 () Bool (= (mod (- let44 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Int fresh_pf7_div_q_bit5)
(define-fun let47 () (_ BitVec 1) ((_ extract 5 5) let6))
(define-fun let48 () Bool (= let47 let3))
(define-fun let49 () Int (ite let48 let2 let1))
(define-fun let50 () Bool (= (mod (- let49 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let51 () Int fresh_pf6_div_q_bit4)
(define-fun let52 () (_ BitVec 1) ((_ extract 4 4) let6))
(define-fun let53 () Bool (= let52 let3))
(define-fun let54 () Int (ite let53 let2 let1))
(define-fun let55 () Bool (= (mod (- let54 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let56 () Int fresh_pf5_div_q_bit3)
(define-fun let57 () (_ BitVec 1) ((_ extract 3 3) let6))
(define-fun let58 () Bool (= let57 let3))
(define-fun let59 () Int (ite let58 let2 let1))
(define-fun let60 () Bool (= (mod (- let59 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let61 () Int fresh_pf4_div_q_bit2)
(define-fun let62 () (_ BitVec 1) ((_ extract 2 2) let6))
(define-fun let63 () Bool (= let62 let3))
(define-fun let64 () Int (ite let63 let2 let1))
(define-fun let65 () Bool (= (mod (- let64 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let66 () Int fresh_pf3_div_q_bit1)
(define-fun let67 () (_ BitVec 1) ((_ extract 1 1) let6))
(define-fun let68 () Bool (= let67 let3))
(define-fun let69 () Int (ite let68 let2 let1))
(define-fun let70 () Bool (= (mod (- let69 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let71 () Int fresh_pf2_div_q_bit0)
(define-fun let72 () (_ BitVec 1) ((_ extract 0 0) let6))
(define-fun let73 () Bool (= let72 let3))
(define-fun let74 () Int (ite let73 let2 let1))
(define-fun let75 () Bool (= (mod (- let74 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let76 () Bool (and let75 let70 let65 let60 let55 let50 let45 let40 let35 let30 let25 let20 let15 let10))
(define-fun let77 () Int fresh_pf46_cmp_bit14)
(define-fun let78 () Int fresh_pf31_is_zero)
(define-fun let79 () Int (- let78))
(define-fun let80 () Int (+ let79 let2))
(define-fun let81 () Int (* let80 let77))
(define-fun let82 () Bool (= (mod (- let81 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let83 () Int 16384)
(define-fun let84 () Int 8192)
(define-fun let85 () (_ BitVec 1) ((_ extract 13 13) let4))
(define-fun let86 () Bool (= let85 let3))
(define-fun let87 () Int (ite let86 let84 let1))
(define-fun let88 () Int 4096)
(define-fun let89 () (_ BitVec 1) ((_ extract 12 12) let4))
(define-fun let90 () Bool (= let89 let3))
(define-fun let91 () Int (ite let90 let88 let1))
(define-fun let92 () Int 2048)
(define-fun let93 () (_ BitVec 1) ((_ extract 11 11) let4))
(define-fun let94 () Bool (= let93 let3))
(define-fun let95 () Int (ite let94 let92 let1))
(define-fun let96 () Int 1024)
(define-fun let97 () (_ BitVec 1) ((_ extract 10 10) let4))
(define-fun let98 () Bool (= let97 let3))
(define-fun let99 () Int (ite let98 let96 let1))
(define-fun let100 () Int 512)
(define-fun let101 () (_ BitVec 1) ((_ extract 9 9) let4))
(define-fun let102 () Bool (= let101 let3))
(define-fun let103 () Int (ite let102 let100 let1))
(define-fun let104 () Int 256)
(define-fun let105 () (_ BitVec 1) ((_ extract 8 8) let4))
(define-fun let106 () Bool (= let105 let3))
(define-fun let107 () Int (ite let106 let104 let1))
(define-fun let108 () Int 128)
(define-fun let109 () (_ BitVec 1) ((_ extract 7 7) let4))
(define-fun let110 () Bool (= let109 let3))
(define-fun let111 () Int (ite let110 let108 let1))
(define-fun let112 () Int 64)
(define-fun let113 () (_ BitVec 1) ((_ extract 6 6) let4))
(define-fun let114 () Bool (= let113 let3))
(define-fun let115 () Int (ite let114 let112 let1))
(define-fun let116 () Int 32)
(define-fun let117 () (_ BitVec 1) ((_ extract 5 5) let4))
(define-fun let118 () Bool (= let117 let3))
(define-fun let119 () Int (ite let118 let116 let1))
(define-fun let120 () Int 16)
(define-fun let121 () (_ BitVec 1) ((_ extract 4 4) let4))
(define-fun let122 () Bool (= let121 let3))
(define-fun let123 () Int (ite let122 let120 let1))
(define-fun let124 () Int 8)
(define-fun let125 () (_ BitVec 1) ((_ extract 3 3) let4))
(define-fun let126 () Bool (= let125 let3))
(define-fun let127 () Int (ite let126 let124 let1))
(define-fun let128 () Int 4)
(define-fun let129 () (_ BitVec 1) ((_ extract 2 2) let4))
(define-fun let130 () Bool (= let129 let3))
(define-fun let131 () Int (ite let130 let128 let1))
(define-fun let132 () Int 2)
(define-fun let133 () (_ BitVec 1) ((_ extract 1 1) let4))
(define-fun let134 () Bool (= let133 let3))
(define-fun let135 () Int (ite let134 let132 let1))
(define-fun let136 () (_ BitVec 1) ((_ extract 0 0) let4))
(define-fun let137 () Bool (= let136 let3))
(define-fun let138 () Int (ite let137 let2 let1))
(define-fun let139 () Int (+ let138 let135 let131 let127 let123 let119 let115 let111 let107 let103 let99 let95 let91 let87))
(define-fun let140 () Int (- let139))
(define-fun let141 () Int fresh_pf1_div_r)
(define-fun let142 () Int (+ let141 let140 let83))
(define-fun let143 () Int (* let77 let83))
(define-fun let144 () Int fresh_pf45_cmp_bit13)
(define-fun let145 () Int (* let144 let84))
(define-fun let146 () Int fresh_pf44_cmp_bit12)
(define-fun let147 () Int (* let146 let88))
(define-fun let148 () Int fresh_pf43_cmp_bit11)
(define-fun let149 () Int (* let148 let92))
(define-fun let150 () Int fresh_pf42_cmp_bit10)
(define-fun let151 () Int (* let150 let96))
(define-fun let152 () Int fresh_pf41_cmp_bit9)
(define-fun let153 () Int (* let152 let100))
(define-fun let154 () Int fresh_pf40_cmp_bit8)
(define-fun let155 () Int (* let154 let104))
(define-fun let156 () Int fresh_pf39_cmp_bit7)
(define-fun let157 () Int (* let156 let108))
(define-fun let158 () Int fresh_pf38_cmp_bit6)
(define-fun let159 () Int (* let158 let112))
(define-fun let160 () Int fresh_pf37_cmp_bit5)
(define-fun let161 () Int (* let160 let116))
(define-fun let162 () Int fresh_pf36_cmp_bit4)
(define-fun let163 () Int (* let162 let120))
(define-fun let164 () Int fresh_pf35_cmp_bit3)
(define-fun let165 () Int (* let164 let124))
(define-fun let166 () Int fresh_pf34_cmp_bit2)
(define-fun let167 () Int (* let166 let128))
(define-fun let168 () Int fresh_pf33_cmp_bit1)
(define-fun let169 () Int (* let168 let132))
(define-fun let170 () Int fresh_pf32_cmp_bit0)
(define-fun let171 () Int (+ let170 let169 let167 let165 let163 let161 let159 let157 let155 let153 let151 let149 let147 let145 let143))
(define-fun let172 () Bool (= (mod (- let171 let142) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let173 () Int (* let77 let77))
(define-fun let174 () Bool (= (mod (- let173 let77) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let175 () Int (* let144 let144))
(define-fun let176 () Bool (= (mod (- let175 let144) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let177 () Int (* let146 let146))
(define-fun let178 () Bool (= (mod (- let177 let146) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let179 () Int (* let148 let148))
(define-fun let180 () Bool (= (mod (- let179 let148) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let181 () Int (* let150 let150))
(define-fun let182 () Bool (= (mod (- let181 let150) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let183 () Int (* let152 let152))
(define-fun let184 () Bool (= (mod (- let183 let152) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let185 () Int (* let154 let154))
(define-fun let186 () Bool (= (mod (- let185 let154) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let187 () Int (* let156 let156))
(define-fun let188 () Bool (= (mod (- let187 let156) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let189 () Int (* let158 let158))
(define-fun let190 () Bool (= (mod (- let189 let158) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let191 () Int (* let160 let160))
(define-fun let192 () Bool (= (mod (- let191 let160) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let193 () Int (* let162 let162))
(define-fun let194 () Bool (= (mod (- let193 let162) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let195 () Int (* let164 let164))
(define-fun let196 () Bool (= (mod (- let195 let164) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let197 () Int (* let166 let166))
(define-fun let198 () Bool (= (mod (- let197 let166) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let199 () Int (* let168 let168))
(define-fun let200 () Bool (= (mod (- let199 let168) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let201 () Int (* let170 let170))
(define-fun let202 () Bool (= (mod (- let201 let170) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let203 () Int 52435875175126190479447740508185965837690552500527637822603658699938581168130)
(define-fun let204 () Int fresh_pf0_div_q)
(define-fun let205 () Int (+ let204 let203))
(define-fun let206 () Int (* let78 let205))
(define-fun let207 () Bool (= (mod (- let206 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let208 () Int fresh_pf30_is_zero_inv)
(define-fun let209 () Int (* let208 let205))
(define-fun let210 () Bool (= (mod (- let209 let80) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let211 () Int (- let141))
(define-fun let212 () (_ BitVec 1) ((_ extract 13 13) let5))
(define-fun let213 () Bool (= let212 let3))
(define-fun let214 () Int (ite let213 let84 let1))
(define-fun let215 () (_ BitVec 1) ((_ extract 12 12) let5))
(define-fun let216 () Bool (= let215 let3))
(define-fun let217 () Int (ite let216 let88 let1))
(define-fun let218 () (_ BitVec 1) ((_ extract 11 11) let5))
(define-fun let219 () Bool (= let218 let3))
(define-fun let220 () Int (ite let219 let92 let1))
(define-fun let221 () (_ BitVec 1) ((_ extract 10 10) let5))
(define-fun let222 () Bool (= let221 let3))
(define-fun let223 () Int (ite let222 let96 let1))
(define-fun let224 () (_ BitVec 1) ((_ extract 9 9) let5))
(define-fun let225 () Bool (= let224 let3))
(define-fun let226 () Int (ite let225 let100 let1))
(define-fun let227 () (_ BitVec 1) ((_ extract 8 8) let5))
(define-fun let228 () Bool (= let227 let3))
(define-fun let229 () Int (ite let228 let104 let1))
(define-fun let230 () (_ BitVec 1) ((_ extract 7 7) let5))
(define-fun let231 () Bool (= let230 let3))
(define-fun let232 () Int (ite let231 let108 let1))
(define-fun let233 () (_ BitVec 1) ((_ extract 6 6) let5))
(define-fun let234 () Bool (= let233 let3))
(define-fun let235 () Int (ite let234 let112 let1))
(define-fun let236 () (_ BitVec 1) ((_ extract 5 5) let5))
(define-fun let237 () Bool (= let236 let3))
(define-fun let238 () Int (ite let237 let116 let1))
(define-fun let239 () (_ BitVec 1) ((_ extract 4 4) let5))
(define-fun let240 () Bool (= let239 let3))
(define-fun let241 () Int (ite let240 let120 let1))
(define-fun let242 () (_ BitVec 1) ((_ extract 3 3) let5))
(define-fun let243 () Bool (= let242 let3))
(define-fun let244 () Int (ite let243 let124 let1))
(define-fun let245 () (_ BitVec 1) ((_ extract 2 2) let5))
(define-fun let246 () Bool (= let245 let3))
(define-fun let247 () Int (ite let246 let128 let1))
(define-fun let248 () (_ BitVec 1) ((_ extract 1 1) let5))
(define-fun let249 () Bool (= let248 let3))
(define-fun let250 () Int (ite let249 let132 let1))
(define-fun let251 () (_ BitVec 1) ((_ extract 0 0) let5))
(define-fun let252 () Bool (= let251 let3))
(define-fun let253 () Int (ite let252 let2 let1))
(define-fun let254 () Int (+ let253 let250 let247 let244 let241 let238 let235 let232 let229 let226 let223 let220 let217 let214))
(define-fun let255 () Int (+ let254 let211))
(define-fun let256 () Int (* let204 let139))
(define-fun let257 () Bool (= (mod (- let256 let255) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let258 () Int fresh_pf29_div_r_bit13)
(define-fun let259 () Int (* let258 let84))
(define-fun let260 () Int fresh_pf28_div_r_bit12)
(define-fun let261 () Int (* let260 let88))
(define-fun let262 () Int fresh_pf27_div_r_bit11)
(define-fun let263 () Int (* let262 let92))
(define-fun let264 () Int fresh_pf26_div_r_bit10)
(define-fun let265 () Int (* let264 let96))
(define-fun let266 () Int fresh_pf25_div_r_bit9)
(define-fun let267 () Int (* let266 let100))
(define-fun let268 () Int fresh_pf24_div_r_bit8)
(define-fun let269 () Int (* let268 let104))
(define-fun let270 () Int fresh_pf23_div_r_bit7)
(define-fun let271 () Int (* let270 let108))
(define-fun let272 () Int fresh_pf22_div_r_bit6)
(define-fun let273 () Int (* let272 let112))
(define-fun let274 () Int fresh_pf21_div_r_bit5)
(define-fun let275 () Int (* let274 let116))
(define-fun let276 () Int fresh_pf20_div_r_bit4)
(define-fun let277 () Int (* let276 let120))
(define-fun let278 () Int fresh_pf19_div_r_bit3)
(define-fun let279 () Int (* let278 let124))
(define-fun let280 () Int fresh_pf18_div_r_bit2)
(define-fun let281 () Int (* let280 let128))
(define-fun let282 () Int fresh_pf17_div_r_bit1)
(define-fun let283 () Int (* let282 let132))
(define-fun let284 () Int fresh_pf16_div_r_bit0)
(define-fun let285 () Int (+ let284 let283 let281 let279 let277 let275 let273 let271 let269 let267 let265 let263 let261 let259))
(define-fun let286 () Bool (= (mod (- let285 let141) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let287 () Int (* let258 let258))
(define-fun let288 () Bool (= (mod (- let287 let258) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let289 () Int (* let260 let260))
(define-fun let290 () Bool (= (mod (- let289 let260) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let291 () Int (* let262 let262))
(define-fun let292 () Bool (= (mod (- let291 let262) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let293 () Int (* let264 let264))
(define-fun let294 () Bool (= (mod (- let293 let264) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let295 () Int (* let266 let266))
(define-fun let296 () Bool (= (mod (- let295 let266) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let297 () Int (* let268 let268))
(define-fun let298 () Bool (= (mod (- let297 let268) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let299 () Int (* let270 let270))
(define-fun let300 () Bool (= (mod (- let299 let270) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let301 () Int (* let272 let272))
(define-fun let302 () Bool (= (mod (- let301 let272) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let303 () Int (* let274 let274))
(define-fun let304 () Bool (= (mod (- let303 let274) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let305 () Int (* let276 let276))
(define-fun let306 () Bool (= (mod (- let305 let276) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let307 () Int (* let278 let278))
(define-fun let308 () Bool (= (mod (- let307 let278) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let309 () Int (* let280 let280))
(define-fun let310 () Bool (= (mod (- let309 let280) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let311 () Int (* let282 let282))
(define-fun let312 () Bool (= (mod (- let311 let282) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let313 () Int (* let284 let284))
(define-fun let314 () Bool (= (mod (- let313 let284) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let315 () Int (* let0 let84))
(define-fun let316 () Int (* let11 let88))
(define-fun let317 () Int (* let16 let92))
(define-fun let318 () Int (* let21 let96))
(define-fun let319 () Int (* let26 let100))
(define-fun let320 () Int (* let31 let104))
(define-fun let321 () Int (* let36 let108))
(define-fun let322 () Int (* let41 let112))
(define-fun let323 () Int (* let46 let116))
(define-fun let324 () Int (* let51 let120))
(define-fun let325 () Int (* let56 let124))
(define-fun let326 () Int (* let61 let128))
(define-fun let327 () Int (* let66 let132))
(define-fun let328 () Int (+ let71 let327 let326 let325 let324 let323 let322 let321 let320 let319 let318 let317 let316 let315))
(define-fun let329 () Bool (= (mod (- let328 let204) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let330 () Int (* let0 let0))
(define-fun let331 () Bool (= (mod (- let330 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let332 () Int (* let11 let11))
(define-fun let333 () Bool (= (mod (- let332 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let334 () Int (* let16 let16))
(define-fun let335 () Bool (= (mod (- let334 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let336 () Int (* let21 let21))
(define-fun let337 () Bool (= (mod (- let336 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let338 () Int (* let26 let26))
(define-fun let339 () Bool (= (mod (- let338 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let340 () Int (* let31 let31))
(define-fun let341 () Bool (= (mod (- let340 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let342 () Int (* let36 let36))
(define-fun let343 () Bool (= (mod (- let342 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let344 () Int (* let41 let41))
(define-fun let345 () Bool (= (mod (- let344 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let346 () Int (* let46 let46))
(define-fun let347 () Bool (= (mod (- let346 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let348 () Int (* let51 let51))
(define-fun let349 () Bool (= (mod (- let348 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let350 () Int (* let56 let56))
(define-fun let351 () Bool (= (mod (- let350 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let352 () Int (* let61 let61))
(define-fun let353 () Bool (= (mod (- let352 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let354 () Int (* let66 let66))
(define-fun let355 () Bool (= (mod (- let354 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let356 () Int (* let71 let71))
(define-fun let357 () Bool (= (mod (- let356 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let358 () Bool (and let357 let355 let353 let351 let349 let347 let345 let343 let341 let339 let337 let335 let333 let331 let329 let314 let312 let310 let308 let306 let304 let302 let300 let298 let296 let294 let292 let290 let288 let286 let257 let210 let207 let202 let200 let198 let196 let194 let192 let190 let188 let186 let184 let182 let180 let178 let176 let174 let172 let82))
(define-fun let359 () Bool (=> let358 let76))
(define-fun let360 () Bool (not let359))
(define-fun let71!p () (Poly Int) (PConst fresh_pf2_div_q_bit0))
(define-fun let356!p () (Poly Int) (PMul let71!p let71!p))
(define-fun let66!p () (Poly Int) (PConst fresh_pf3_div_q_bit1))
(define-fun let354!p () (Poly Int) (PMul let66!p let66!p))
(define-fun let61!p () (Poly Int) (PConst fresh_pf4_div_q_bit2))
(define-fun let352!p () (Poly Int) (PMul let61!p let61!p))
(define-fun let56!p () (Poly Int) (PConst fresh_pf5_div_q_bit3))
(define-fun let350!p () (Poly Int) (PMul let56!p let56!p))
(define-fun let51!p () (Poly Int) (PConst fresh_pf6_div_q_bit4))
(define-fun let348!p () (Poly Int) (PMul let51!p let51!p))
(define-fun let46!p () (Poly Int) (PConst fresh_pf7_div_q_bit5))
(define-fun let346!p () (Poly Int) (PMul let46!p let46!p))
(define-fun let41!p () (Poly Int) (PConst fresh_pf8_div_q_bit6))
(define-fun let344!p () (Poly Int) (PMul let41!p let41!p))
(define-fun let36!p () (Poly Int) (PConst fresh_pf9_div_q_bit7))
(define-fun let342!p () (Poly Int) (PMul let36!p let36!p))
(define-fun let31!p () (Poly Int) (PConst fresh_pf10_div_q_bit8))
(define-fun let340!p () (Poly Int) (PMul let31!p let31!p))
(define-fun let26!p () (Poly Int) (PConst fresh_pf11_div_q_bit9))
(define-fun let338!p () (Poly Int) (PMul let26!p let26!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf12_div_q_bit10))
(define-fun let336!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf13_div_q_bit11))
(define-fun let334!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let11!p () (Poly Int) (PConst fresh_pf14_div_q_bit12))
(define-fun let332!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf15_div_q_bit13))
(define-fun let330!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let132!p () (Poly Int) (PConst 2))
(define-fun let327!p () (Poly Int) (PMul let66!p let132!p))
(define-fun let128!p () (Poly Int) (PConst 4))
(define-fun let326!p () (Poly Int) (PMul let61!p let128!p))
(define-fun let124!p () (Poly Int) (PConst 8))
(define-fun let325!p () (Poly Int) (PMul let56!p let124!p))
(define-fun let120!p () (Poly Int) (PConst 16))
(define-fun let324!p () (Poly Int) (PMul let51!p let120!p))
(define-fun let116!p () (Poly Int) (PConst 32))
(define-fun let323!p () (Poly Int) (PMul let46!p let116!p))
(define-fun let112!p () (Poly Int) (PConst 64))
(define-fun let322!p () (Poly Int) (PMul let41!p let112!p))
(define-fun let108!p () (Poly Int) (PConst 128))
(define-fun let321!p () (Poly Int) (PMul let36!p let108!p))
(define-fun let104!p () (Poly Int) (PConst 256))
(define-fun let320!p () (Poly Int) (PMul let31!p let104!p))
(define-fun let100!p () (Poly Int) (PConst 512))
(define-fun let319!p () (Poly Int) (PMul let26!p let100!p))
(define-fun let96!p () (Poly Int) (PConst 1024))
(define-fun let318!p () (Poly Int) (PMul let21!p let96!p))
(define-fun let92!p () (Poly Int) (PConst 2048))
(define-fun let317!p () (Poly Int) (PMul let16!p let92!p))
(define-fun let88!p () (Poly Int) (PConst 4096))
(define-fun let316!p () (Poly Int) (PMul let11!p let88!p))
(define-fun let84!p () (Poly Int) (PConst 8192))
(define-fun let315!p () (Poly Int) (PMul let0!p let84!p))
(define-fun let328!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let71!p let327!p) let326!p) let325!p) let324!p) let323!p) let322!p) let321!p) let320!p) let319!p) let318!p) let317!p) let316!p) let315!p))
(define-fun let204!p () (Poly Int) (PConst fresh_pf0_div_q))
(define-fun let284!p () (Poly Int) (PConst fresh_pf16_div_r_bit0))
(define-fun let313!p () (Poly Int) (PMul let284!p let284!p))
(define-fun let282!p () (Poly Int) (PConst fresh_pf17_div_r_bit1))
(define-fun let311!p () (Poly Int) (PMul let282!p let282!p))
(define-fun let280!p () (Poly Int) (PConst fresh_pf18_div_r_bit2))
(define-fun let309!p () (Poly Int) (PMul let280!p let280!p))
(define-fun let278!p () (Poly Int) (PConst fresh_pf19_div_r_bit3))
(define-fun let307!p () (Poly Int) (PMul let278!p let278!p))
(define-fun let276!p () (Poly Int) (PConst fresh_pf20_div_r_bit4))
(define-fun let305!p () (Poly Int) (PMul let276!p let276!p))
(define-fun let274!p () (Poly Int) (PConst fresh_pf21_div_r_bit5))
(define-fun let303!p () (Poly Int) (PMul let274!p let274!p))
(define-fun let272!p () (Poly Int) (PConst fresh_pf22_div_r_bit6))
(define-fun let301!p () (Poly Int) (PMul let272!p let272!p))
(define-fun let270!p () (Poly Int) (PConst fresh_pf23_div_r_bit7))
(define-fun let299!p () (Poly Int) (PMul let270!p let270!p))
(define-fun let268!p () (Poly Int) (PConst fresh_pf24_div_r_bit8))
(define-fun let297!p () (Poly Int) (PMul let268!p let268!p))
(define-fun let266!p () (Poly Int) (PConst fresh_pf25_div_r_bit9))
(define-fun let295!p () (Poly Int) (PMul let266!p let266!p))
(define-fun let264!p () (Poly Int) (PConst fresh_pf26_div_r_bit10))
(define-fun let293!p () (Poly Int) (PMul let264!p let264!p))
(define-fun let262!p () (Poly Int) (PConst fresh_pf27_div_r_bit11))
(define-fun let291!p () (Poly Int) (PMul let262!p let262!p))
(define-fun let260!p () (Poly Int) (PConst fresh_pf28_div_r_bit12))
(define-fun let289!p () (Poly Int) (PMul let260!p let260!p))
(define-fun let258!p () (Poly Int) (PConst fresh_pf29_div_r_bit13))
(define-fun let287!p () (Poly Int) (PMul let258!p let258!p))
(define-fun let283!p () (Poly Int) (PMul let282!p let132!p))
(define-fun let281!p () (Poly Int) (PMul let280!p let128!p))
(define-fun let279!p () (Poly Int) (PMul let278!p let124!p))
(define-fun let277!p () (Poly Int) (PMul let276!p let120!p))
(define-fun let275!p () (Poly Int) (PMul let274!p let116!p))
(define-fun let273!p () (Poly Int) (PMul let272!p let112!p))
(define-fun let271!p () (Poly Int) (PMul let270!p let108!p))
(define-fun let269!p () (Poly Int) (PMul let268!p let104!p))
(define-fun let267!p () (Poly Int) (PMul let266!p let100!p))
(define-fun let265!p () (Poly Int) (PMul let264!p let96!p))
(define-fun let263!p () (Poly Int) (PMul let262!p let92!p))
(define-fun let261!p () (Poly Int) (PMul let260!p let88!p))
(define-fun let259!p () (Poly Int) (PMul let258!p let84!p))
(define-fun let285!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let284!p let283!p) let281!p) let279!p) let277!p) let275!p) let273!p) let271!p) let269!p) let267!p) let265!p) let263!p) let261!p) let259!p))
(define-fun let141!p () (Poly Int) (PConst fresh_pf1_div_r))
(define-fun let2!p () (Poly Int) (PConst 1))
(define-fun let1!p () (Poly Int) (PConst 0))
(define-fun let138!p () (Poly Int) (PAdd (PMul (PConst sel_1) let2!p) (PMul (PSub (PConst 1) (PConst sel_1)) let1!p)))
(define-fun let135!p () (Poly Int) (PAdd (PMul (PConst sel_2) let132!p) (PMul (PSub (PConst 1) (PConst sel_2)) let1!p)))
(define-fun let131!p () (Poly Int) (PAdd (PMul (PConst sel_3) let128!p) (PMul (PSub (PConst 1) (PConst sel_3)) let1!p)))
(define-fun let127!p () (Poly Int) (PAdd (PMul (PConst sel_4) let124!p) (PMul (PSub (PConst 1) (PConst sel_4)) let1!p)))
(define-fun let123!p () (Poly Int) (PAdd (PMul (PConst sel_5) let120!p) (PMul (PSub (PConst 1) (PConst sel_5)) let1!p)))
(define-fun let119!p () (Poly Int) (PAdd (PMul (PConst sel_6) let116!p) (PMul (PSub (PConst 1) (PConst sel_6)) let1!p)))
(define-fun let115!p () (Poly Int) (PAdd (PMul (PConst sel_7) let112!p) (PMul (PSub (PConst 1) (PConst sel_7)) let1!p)))
(define-fun let111!p () (Poly Int) (PAdd (PMul (PConst sel_8) let108!p) (PMul (PSub (PConst 1) (PConst sel_8)) let1!p)))
(define-fun let107!p () (Poly Int) (PAdd (PMul (PConst sel_9) let104!p) (PMul (PSub (PConst 1) (PConst sel_9)) let1!p)))
(define-fun let103!p () (Poly Int) (PAdd (PMul (PConst sel_10) let100!p) (PMul (PSub (PConst 1) (PConst sel_10)) let1!p)))
(define-fun let99!p () (Poly Int) (PAdd (PMul (PConst sel_11) let96!p) (PMul (PSub (PConst 1) (PConst sel_11)) let1!p)))
(define-fun let95!p () (Poly Int) (PAdd (PMul (PConst sel_12) let92!p) (PMul (PSub (PConst 1) (PConst sel_12)) let1!p)))
(define-fun let91!p () (Poly Int) (PAdd (PMul (PConst sel_13) let88!p) (PMul (PSub (PConst 1) (PConst sel_13)) let1!p)))
(define-fun let87!p () (Poly Int) (PAdd (PMul (PConst sel_14) let84!p) (PMul (PSub (PConst 1) (PConst sel_14)) let1!p)))
(define-fun let139!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let138!p let135!p) let131!p) let127!p) let123!p) let119!p) let115!p) let111!p) let107!p) let103!p) let99!p) let95!p) let91!p) let87!p))
(define-fun let256!p () (Poly Int) (PMul let204!p let139!p))
(define-fun let253!p () (Poly Int) (PAdd (PMul (PConst sel_15) let2!p) (PMul (PSub (PConst 1) (PConst sel_15)) let1!p)))
(define-fun let250!p () (Poly Int) (PAdd (PMul (PConst sel_16) let132!p) (PMul (PSub (PConst 1) (PConst sel_16)) let1!p)))
(define-fun let247!p () (Poly Int) (PAdd (PMul (PConst sel_17) let128!p) (PMul (PSub (PConst 1) (PConst sel_17)) let1!p)))
(define-fun let244!p () (Poly Int) (PAdd (PMul (PConst sel_18) let124!p) (PMul (PSub (PConst 1) (PConst sel_18)) let1!p)))
(define-fun let241!p () (Poly Int) (PAdd (PMul (PConst sel_19) let120!p) (PMul (PSub (PConst 1) (PConst sel_19)) let1!p)))
(define-fun let238!p () (Poly Int) (PAdd (PMul (PConst sel_20) let116!p) (PMul (PSub (PConst 1) (PConst sel_20)) let1!p)))
(define-fun let235!p () (Poly Int) (PAdd (PMul (PConst sel_21) let112!p) (PMul (PSub (PConst 1) (PConst sel_21)) let1!p)))
(define-fun let232!p () (Poly Int) (PAdd (PMul (PConst sel_22) let108!p) (PMul (PSub (PConst 1) (PConst sel_22)) let1!p)))
(define-fun let229!p () (Poly Int) (PAdd (PMul (PConst sel_23) let104!p) (PMul (PSub (PConst 1) (PConst sel_23)) let1!p)))
(define-fun let226!p () (Poly Int) (PAdd (PMul (PConst sel_24) let100!p) (PMul (PSub (PConst 1) (PConst sel_24)) let1!p)))
(define-fun let223!p () (Poly Int) (PAdd (PMul (PConst sel_25) let96!p) (PMul (PSub (PConst 1) (PConst sel_25)) let1!p)))
(define-fun let220!p () (Poly Int) (PAdd (PMul (PConst sel_26) let92!p) (PMul (PSub (PConst 1) (PConst sel_26)) let1!p)))
(define-fun let217!p () (Poly Int) (PAdd (PMul (PConst sel_27) let88!p) (PMul (PSub (PConst 1) (PConst sel_27)) let1!p)))
(define-fun let214!p () (Poly Int) (PAdd (PMul (PConst sel_28) let84!p) (PMul (PSub (PConst 1) (PConst sel_28)) let1!p)))
(define-fun let254!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let253!p let250!p) let247!p) let244!p) let241!p) let238!p) let235!p) let232!p) let229!p) let226!p) let223!p) let220!p) let217!p) let214!p))
(define-fun let211!p () (Poly Int) (PNeg let141!p))
(define-fun let255!p () (Poly Int) (PAdd let254!p let211!p))
(define-fun let208!p () (Poly Int) (PConst fresh_pf30_is_zero_inv))
(define-fun let203!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581168130))
(define-fun let205!p () (Poly Int) (PAdd let204!p let203!p))
(define-fun let209!p () (Poly Int) (PMul let208!p let205!p))
(define-fun let78!p () (Poly Int) (PConst fresh_pf31_is_zero))
(define-fun let79!p () (Poly Int) (PNeg let78!p))
(define-fun let80!p () (Poly Int) (PAdd let79!p let2!p))
(define-fun let206!p () (Poly Int) (PMul let78!p let205!p))
(define-fun let170!p () (Poly Int) (PConst fresh_pf32_cmp_bit0))
(define-fun let201!p () (Poly Int) (PMul let170!p let170!p))
(define-fun let168!p () (Poly Int) (PConst fresh_pf33_cmp_bit1))
(define-fun let199!p () (Poly Int) (PMul let168!p let168!p))
(define-fun let166!p () (Poly Int) (PConst fresh_pf34_cmp_bit2))
(define-fun let197!p () (Poly Int) (PMul let166!p let166!p))
(define-fun let164!p () (Poly Int) (PConst fresh_pf35_cmp_bit3))
(define-fun let195!p () (Poly Int) (PMul let164!p let164!p))
(define-fun let162!p () (Poly Int) (PConst fresh_pf36_cmp_bit4))
(define-fun let193!p () (Poly Int) (PMul let162!p let162!p))
(define-fun let160!p () (Poly Int) (PConst fresh_pf37_cmp_bit5))
(define-fun let191!p () (Poly Int) (PMul let160!p let160!p))
(define-fun let158!p () (Poly Int) (PConst fresh_pf38_cmp_bit6))
(define-fun let189!p () (Poly Int) (PMul let158!p let158!p))
(define-fun let156!p () (Poly Int) (PConst fresh_pf39_cmp_bit7))
(define-fun let187!p () (Poly Int) (PMul let156!p let156!p))
(define-fun let154!p () (Poly Int) (PConst fresh_pf40_cmp_bit8))
(define-fun let185!p () (Poly Int) (PMul let154!p let154!p))
(define-fun let152!p () (Poly Int) (PConst fresh_pf41_cmp_bit9))
(define-fun let183!p () (Poly Int) (PMul let152!p let152!p))
(define-fun let150!p () (Poly Int) (PConst fresh_pf42_cmp_bit10))
(define-fun let181!p () (Poly Int) (PMul let150!p let150!p))
(define-fun let148!p () (Poly Int) (PConst fresh_pf43_cmp_bit11))
(define-fun let179!p () (Poly Int) (PMul let148!p let148!p))
(define-fun let146!p () (Poly Int) (PConst fresh_pf44_cmp_bit12))
(define-fun let177!p () (Poly Int) (PMul let146!p let146!p))
(define-fun let144!p () (Poly Int) (PConst fresh_pf45_cmp_bit13))
(define-fun let175!p () (Poly Int) (PMul let144!p let144!p))
(define-fun let77!p () (Poly Int) (PConst fresh_pf46_cmp_bit14))
(define-fun let173!p () (Poly Int) (PMul let77!p let77!p))
(define-fun let169!p () (Poly Int) (PMul let168!p let132!p))
(define-fun let167!p () (Poly Int) (PMul let166!p let128!p))
(define-fun let165!p () (Poly Int) (PMul let164!p let124!p))
(define-fun let163!p () (Poly Int) (PMul let162!p let120!p))
(define-fun let161!p () (Poly Int) (PMul let160!p let116!p))
(define-fun let159!p () (Poly Int) (PMul let158!p let112!p))
(define-fun let157!p () (Poly Int) (PMul let156!p let108!p))
(define-fun let155!p () (Poly Int) (PMul let154!p let104!p))
(define-fun let153!p () (Poly Int) (PMul let152!p let100!p))
(define-fun let151!p () (Poly Int) (PMul let150!p let96!p))
(define-fun let149!p () (Poly Int) (PMul let148!p let92!p))
(define-fun let147!p () (Poly Int) (PMul let146!p let88!p))
(define-fun let145!p () (Poly Int) (PMul let144!p let84!p))
(define-fun let83!p () (Poly Int) (PConst 16384))
(define-fun let143!p () (Poly Int) (PMul let77!p let83!p))
(define-fun let171!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let170!p let169!p) let167!p) let165!p) let163!p) let161!p) let159!p) let157!p) let155!p) let153!p) let151!p) let149!p) let147!p) let145!p) let143!p))
(define-fun let140!p () (Poly Int) (PNeg let139!p))
(define-fun let142!p () (Poly Int) (PAdd (PAdd let141!p let140!p) let83!p))
(define-fun let81!p () (Poly Int) (PMul let80!p let77!p))
; native part
(assert (>= fresh_pf15_div_q_bit13 0)) ; native 0
(assert (< fresh_pf15_div_q_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf14_div_q_bit12 0)) ; native 2
(assert (< fresh_pf14_div_q_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf13_div_q_bit11 0)) ; native 4
(assert (< fresh_pf13_div_q_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf12_div_q_bit10 0)) ; native 6
(assert (< fresh_pf12_div_q_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf11_div_q_bit9 0)) ; native 8
(assert (< fresh_pf11_div_q_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf10_div_q_bit8 0)) ; native 10
(assert (< fresh_pf10_div_q_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf9_div_q_bit7 0)) ; native 12
(assert (< fresh_pf9_div_q_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf8_div_q_bit6 0)) ; native 14
(assert (< fresh_pf8_div_q_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf7_div_q_bit5 0)) ; native 16
(assert (< fresh_pf7_div_q_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf6_div_q_bit4 0)) ; native 18
(assert (< fresh_pf6_div_q_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf5_div_q_bit3 0)) ; native 20
(assert (< fresh_pf5_div_q_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf4_div_q_bit2 0)) ; native 22
(assert (< fresh_pf4_div_q_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf3_div_q_bit1 0)) ; native 24
(assert (< fresh_pf3_div_q_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf2_div_q_bit0 0)) ; native 26
(assert (< fresh_pf2_div_q_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf46_cmp_bit14 0)) ; native 28
(assert (< fresh_pf46_cmp_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf31_is_zero 0)) ; native 30
(assert (< fresh_pf31_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf1_div_r 0)) ; native 32
(assert (< fresh_pf1_div_r 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf45_cmp_bit13 0)) ; native 34
(assert (< fresh_pf45_cmp_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf44_cmp_bit12 0)) ; native 36
(assert (< fresh_pf44_cmp_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf43_cmp_bit11 0)) ; native 38
(assert (< fresh_pf43_cmp_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= fresh_pf42_cmp_bit10 0)) ; native 40
(assert (< fresh_pf42_cmp_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= fresh_pf41_cmp_bit9 0)) ; native 42
(assert (< fresh_pf41_cmp_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= fresh_pf40_cmp_bit8 0)) ; native 44
(assert (< fresh_pf40_cmp_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= fresh_pf39_cmp_bit7 0)) ; native 46
(assert (< fresh_pf39_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= fresh_pf38_cmp_bit6 0)) ; native 48
(assert (< fresh_pf38_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= fresh_pf37_cmp_bit5 0)) ; native 50
(assert (< fresh_pf37_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= fresh_pf36_cmp_bit4 0)) ; native 52
(assert (< fresh_pf36_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= fresh_pf35_cmp_bit3 0)) ; native 54
(assert (< fresh_pf35_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= fresh_pf34_cmp_bit2 0)) ; native 56
(assert (< fresh_pf34_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= fresh_pf33_cmp_bit1 0)) ; native 58
(assert (< fresh_pf33_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= fresh_pf32_cmp_bit0 0)) ; native 60
(assert (< fresh_pf32_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= fresh_pf0_div_q 0)) ; native 62
(assert (< fresh_pf0_div_q 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= fresh_pf30_is_zero_inv 0)) ; native 64
(assert (< fresh_pf30_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= fresh_pf29_div_r_bit13 0)) ; native 66
(assert (< fresh_pf29_div_r_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= fresh_pf28_div_r_bit12 0)) ; native 68
(assert (< fresh_pf28_div_r_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= fresh_pf27_div_r_bit11 0)) ; native 70
(assert (< fresh_pf27_div_r_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= fresh_pf26_div_r_bit10 0)) ; native 72
(assert (< fresh_pf26_div_r_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= fresh_pf25_div_r_bit9 0)) ; native 74
(assert (< fresh_pf25_div_r_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert (>= fresh_pf24_div_r_bit8 0)) ; native 76
(assert (< fresh_pf24_div_r_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 77
(assert (>= fresh_pf23_div_r_bit7 0)) ; native 78
(assert (< fresh_pf23_div_r_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 79
(assert (>= fresh_pf22_div_r_bit6 0)) ; native 80
(assert (< fresh_pf22_div_r_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 81
(assert (>= fresh_pf21_div_r_bit5 0)) ; native 82
(assert (< fresh_pf21_div_r_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 83
(assert (>= fresh_pf20_div_r_bit4 0)) ; native 84
(assert (< fresh_pf20_div_r_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 85
(assert (>= fresh_pf19_div_r_bit3 0)) ; native 86
(assert (< fresh_pf19_div_r_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 87
(assert (>= fresh_pf18_div_r_bit2 0)) ; native 88
(assert (< fresh_pf18_div_r_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 89
(assert (>= fresh_pf17_div_r_bit1 0)) ; native 90
(assert (< fresh_pf17_div_r_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 91
(assert (>= fresh_pf16_div_r_bit0 0)) ; native 92
(assert (< fresh_pf16_div_r_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 93
(assert let357) ; native 94
(assert let355) ; native 95
(assert let353) ; native 96
(assert let351) ; native 97
(assert let349) ; native 98
(assert let347) ; native 99
(assert let345) ; native 100
(assert let343) ; native 101
(assert let341) ; native 102
(assert let339) ; native 103
(assert let337) ; native 104
(assert let335) ; native 105
(assert let333) ; native 106
(assert let331) ; native 107
(assert let329) ; native 108
(assert let314) ; native 109
(assert let312) ; native 110
(assert let310) ; native 111
(assert let308) ; native 112
(assert let306) ; native 113
(assert let304) ; native 114
(assert let302) ; native 115
(assert let300) ; native 116
(assert let298) ; native 117
(assert let296) ; native 118
(assert let294) ; native 119
(assert let292) ; native 120
(assert let290) ; native 121
(assert let288) ; native 122
(assert let286) ; native 123
(assert let257) ; native 124
(assert let210) ; native 125
(assert let207) ; native 126
(assert let202) ; native 127
(assert let200) ; native 128
(assert let198) ; native 129
(assert let196) ; native 130
(assert let194) ; native 131
(assert let192) ; native 132
(assert let190) ; native 133
(assert let188) ; native 134
(assert let186) ; native 135
(assert let184) ; native 136
(assert let182) ; native 137
(assert let180) ; native 138
(assert let178) ; native 139
(assert let176) ; native 140
(assert let174) ; native 141
(assert let172) ; native 142
(assert let82) ; native 143
(assert (not let76)) ; native 144
; selector definitions
(assert (= sel_1 (ite let137 1 0))) ; def sel_1
(assert (= sel_2 (ite let134 1 0))) ; def sel_2
(assert (= sel_3 (ite let130 1 0))) ; def sel_3
(assert (= sel_4 (ite let126 1 0))) ; def sel_4
(assert (= sel_5 (ite let122 1 0))) ; def sel_5
(assert (= sel_6 (ite let118 1 0))) ; def sel_6
(assert (= sel_7 (ite let114 1 0))) ; def sel_7
(assert (= sel_8 (ite let110 1 0))) ; def sel_8
(assert (= sel_9 (ite let106 1 0))) ; def sel_9
(assert (= sel_10 (ite let102 1 0))) ; def sel_10
(assert (= sel_11 (ite let98 1 0))) ; def sel_11
(assert (= sel_12 (ite let94 1 0))) ; def sel_12
(assert (= sel_13 (ite let90 1 0))) ; def sel_13
(assert (= sel_14 (ite let86 1 0))) ; def sel_14
(assert (= sel_15 (ite let252 1 0))) ; def sel_15
(assert (= sel_16 (ite let249 1 0))) ; def sel_16
(assert (= sel_17 (ite let246 1 0))) ; def sel_17
(assert (= sel_18 (ite let243 1 0))) ; def sel_18
(assert (= sel_19 (ite let240 1 0))) ; def sel_19
(assert (= sel_20 (ite let237 1 0))) ; def sel_20
(assert (= sel_21 (ite let234 1 0))) ; def sel_21
(assert (= sel_22 (ite let231 1 0))) ; def sel_22
(assert (= sel_23 (ite let228 1 0))) ; def sel_23
(assert (= sel_24 (ite let225 1 0))) ; def sel_24
(assert (= sel_25 (ite let222 1 0))) ; def sel_25
(assert (= sel_26 (ite let219 1 0))) ; def sel_26
(assert (= sel_27 (ite let216 1 0))) ; def sel_27
(assert (= sel_28 (ite let213 1 0))) ; def sel_28
; algebraic part
(assert (eqmodP1 let356!p let71!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 94
(assert (eqmodP1 let354!p let66!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 95
(assert (eqmodP1 let352!p let61!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 96
(assert (eqmodP1 let350!p let56!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 97
(assert (eqmodP1 let348!p let51!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 98
(assert (eqmodP1 let346!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 99
(assert (eqmodP1 let344!p let41!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 100
(assert (eqmodP1 let342!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 101
(assert (eqmodP1 let340!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 102
(assert (eqmodP1 let338!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 103
(assert (eqmodP1 let336!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 104
(assert (eqmodP1 let334!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 105
(assert (eqmodP1 let332!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 106
(assert (eqmodP1 let330!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 107
(assert (eqmodP1 let328!p let204!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 108
(assert (eqmodP1 let313!p let284!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 109
(assert (eqmodP1 let311!p let282!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 110
(assert (eqmodP1 let309!p let280!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 111
(assert (eqmodP1 let307!p let278!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 112
(assert (eqmodP1 let305!p let276!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 113
(assert (eqmodP1 let303!p let274!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 114
(assert (eqmodP1 let301!p let272!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 115
(assert (eqmodP1 let299!p let270!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 116
(assert (eqmodP1 let297!p let268!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 117
(assert (eqmodP1 let295!p let266!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 118
(assert (eqmodP1 let293!p let264!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 119
(assert (eqmodP1 let291!p let262!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 120
(assert (eqmodP1 let289!p let260!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 121
(assert (eqmodP1 let287!p let258!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 122
(assert (eqmodP1 let285!p let141!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 123
(assert (eqmodP1 let256!p let255!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 124
(assert (eqmodP1 let209!p let80!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 125
(assert (eqmodP1 let206!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 126
(assert (eqmodP1 let201!p let170!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 127
(assert (eqmodP1 let199!p let168!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 128
(assert (eqmodP1 let197!p let166!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 129
(assert (eqmodP1 let195!p let164!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 130
(assert (eqmodP1 let193!p let162!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 131
(assert (eqmodP1 let191!p let160!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 132
(assert (eqmodP1 let189!p let158!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 133
(assert (eqmodP1 let187!p let156!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 134
(assert (eqmodP1 let185!p let154!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 135
(assert (eqmodP1 let183!p let152!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 136
(assert (eqmodP1 let181!p let150!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 137
(assert (eqmodP1 let179!p let148!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 138
(assert (eqmodP1 let177!p let146!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 139
(assert (eqmodP1 let175!p let144!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 140
(assert (eqmodP1 let173!p let77!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 141
(assert (eqmodP1 let171!p let142!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 142
(assert (eqmodP1 let81!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 143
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
(check-sat)
(exit)
