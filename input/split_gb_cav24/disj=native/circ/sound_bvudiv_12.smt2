; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvudiv_12.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 44/44/44/44 disj 0/0/0/0 neg 1/0/1/0 other 82/0/82/0; selectors 24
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
(declare-fun fresh_pf13_div_q_bit11 () Int)
(declare-fun b () (_ BitVec 12))
(declare-fun a () (_ BitVec 12))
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
(declare-fun fresh_pf40_cmp_bit12 () Int)
(declare-fun fresh_pf27_is_zero () Int)
(declare-fun fresh_pf1_div_r () Int)
(declare-fun fresh_pf39_cmp_bit11 () Int)
(declare-fun fresh_pf38_cmp_bit10 () Int)
(declare-fun fresh_pf37_cmp_bit9 () Int)
(declare-fun fresh_pf36_cmp_bit8 () Int)
(declare-fun fresh_pf35_cmp_bit7 () Int)
(declare-fun fresh_pf34_cmp_bit6 () Int)
(declare-fun fresh_pf33_cmp_bit5 () Int)
(declare-fun fresh_pf32_cmp_bit4 () Int)
(declare-fun fresh_pf31_cmp_bit3 () Int)
(declare-fun fresh_pf30_cmp_bit2 () Int)
(declare-fun fresh_pf29_cmp_bit1 () Int)
(declare-fun fresh_pf28_cmp_bit0 () Int)
(declare-fun fresh_pf0_div_q () Int)
(declare-fun fresh_pf26_is_zero_inv () Int)
(declare-fun fresh_pf25_div_r_bit11 () Int)
(declare-fun fresh_pf24_div_r_bit10 () Int)
(declare-fun fresh_pf23_div_r_bit9 () Int)
(declare-fun fresh_pf22_div_r_bit8 () Int)
(declare-fun fresh_pf21_div_r_bit7 () Int)
(declare-fun fresh_pf20_div_r_bit6 () Int)
(declare-fun fresh_pf19_div_r_bit5 () Int)
(declare-fun fresh_pf18_div_r_bit4 () Int)
(declare-fun fresh_pf17_div_r_bit3 () Int)
(declare-fun fresh_pf16_div_r_bit2 () Int)
(declare-fun fresh_pf15_div_r_bit1 () Int)
(declare-fun fresh_pf14_div_r_bit0 () Int)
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
(define-fun let0 () Int fresh_pf13_div_q_bit11)
(define-fun let1 () Int 0)
(define-fun let2 () Int 1)
(define-fun let3 () (_ BitVec 1) #b1)
(define-fun let4 () (_ BitVec 12) b)
(define-fun let5 () (_ BitVec 12) a)
(define-fun let6 () (_ BitVec 12) (bvudiv let5 let4))
(define-fun let7 () (_ BitVec 1) ((_ extract 11 11) let6))
(define-fun let8 () Bool (= let7 let3))
(define-fun let9 () Int (ite let8 let2 let1))
(define-fun let10 () Bool (= (mod (- let9 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let11 () Int fresh_pf12_div_q_bit10)
(define-fun let12 () (_ BitVec 1) ((_ extract 10 10) let6))
(define-fun let13 () Bool (= let12 let3))
(define-fun let14 () Int (ite let13 let2 let1))
(define-fun let15 () Bool (= (mod (- let14 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Int fresh_pf11_div_q_bit9)
(define-fun let17 () (_ BitVec 1) ((_ extract 9 9) let6))
(define-fun let18 () Bool (= let17 let3))
(define-fun let19 () Int (ite let18 let2 let1))
(define-fun let20 () Bool (= (mod (- let19 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int fresh_pf10_div_q_bit8)
(define-fun let22 () (_ BitVec 1) ((_ extract 8 8) let6))
(define-fun let23 () Bool (= let22 let3))
(define-fun let24 () Int (ite let23 let2 let1))
(define-fun let25 () Bool (= (mod (- let24 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Int fresh_pf9_div_q_bit7)
(define-fun let27 () (_ BitVec 1) ((_ extract 7 7) let6))
(define-fun let28 () Bool (= let27 let3))
(define-fun let29 () Int (ite let28 let2 let1))
(define-fun let30 () Bool (= (mod (- let29 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Int fresh_pf8_div_q_bit6)
(define-fun let32 () (_ BitVec 1) ((_ extract 6 6) let6))
(define-fun let33 () Bool (= let32 let3))
(define-fun let34 () Int (ite let33 let2 let1))
(define-fun let35 () Bool (= (mod (- let34 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let36 () Int fresh_pf7_div_q_bit5)
(define-fun let37 () (_ BitVec 1) ((_ extract 5 5) let6))
(define-fun let38 () Bool (= let37 let3))
(define-fun let39 () Int (ite let38 let2 let1))
(define-fun let40 () Bool (= (mod (- let39 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Int fresh_pf6_div_q_bit4)
(define-fun let42 () (_ BitVec 1) ((_ extract 4 4) let6))
(define-fun let43 () Bool (= let42 let3))
(define-fun let44 () Int (ite let43 let2 let1))
(define-fun let45 () Bool (= (mod (- let44 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Int fresh_pf5_div_q_bit3)
(define-fun let47 () (_ BitVec 1) ((_ extract 3 3) let6))
(define-fun let48 () Bool (= let47 let3))
(define-fun let49 () Int (ite let48 let2 let1))
(define-fun let50 () Bool (= (mod (- let49 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let51 () Int fresh_pf4_div_q_bit2)
(define-fun let52 () (_ BitVec 1) ((_ extract 2 2) let6))
(define-fun let53 () Bool (= let52 let3))
(define-fun let54 () Int (ite let53 let2 let1))
(define-fun let55 () Bool (= (mod (- let54 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let56 () Int fresh_pf3_div_q_bit1)
(define-fun let57 () (_ BitVec 1) ((_ extract 1 1) let6))
(define-fun let58 () Bool (= let57 let3))
(define-fun let59 () Int (ite let58 let2 let1))
(define-fun let60 () Bool (= (mod (- let59 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let61 () Int fresh_pf2_div_q_bit0)
(define-fun let62 () (_ BitVec 1) ((_ extract 0 0) let6))
(define-fun let63 () Bool (= let62 let3))
(define-fun let64 () Int (ite let63 let2 let1))
(define-fun let65 () Bool (= (mod (- let64 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let66 () Bool (and let65 let60 let55 let50 let45 let40 let35 let30 let25 let20 let15 let10))
(define-fun let67 () Int fresh_pf40_cmp_bit12)
(define-fun let68 () Int fresh_pf27_is_zero)
(define-fun let69 () Int (- let68))
(define-fun let70 () Int (+ let69 let2))
(define-fun let71 () Int (* let70 let67))
(define-fun let72 () Bool (= (mod (- let71 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let73 () Int 4096)
(define-fun let74 () Int 2048)
(define-fun let75 () (_ BitVec 1) ((_ extract 11 11) let4))
(define-fun let76 () Bool (= let75 let3))
(define-fun let77 () Int (ite let76 let74 let1))
(define-fun let78 () Int 1024)
(define-fun let79 () (_ BitVec 1) ((_ extract 10 10) let4))
(define-fun let80 () Bool (= let79 let3))
(define-fun let81 () Int (ite let80 let78 let1))
(define-fun let82 () Int 512)
(define-fun let83 () (_ BitVec 1) ((_ extract 9 9) let4))
(define-fun let84 () Bool (= let83 let3))
(define-fun let85 () Int (ite let84 let82 let1))
(define-fun let86 () Int 256)
(define-fun let87 () (_ BitVec 1) ((_ extract 8 8) let4))
(define-fun let88 () Bool (= let87 let3))
(define-fun let89 () Int (ite let88 let86 let1))
(define-fun let90 () Int 128)
(define-fun let91 () (_ BitVec 1) ((_ extract 7 7) let4))
(define-fun let92 () Bool (= let91 let3))
(define-fun let93 () Int (ite let92 let90 let1))
(define-fun let94 () Int 64)
(define-fun let95 () (_ BitVec 1) ((_ extract 6 6) let4))
(define-fun let96 () Bool (= let95 let3))
(define-fun let97 () Int (ite let96 let94 let1))
(define-fun let98 () Int 32)
(define-fun let99 () (_ BitVec 1) ((_ extract 5 5) let4))
(define-fun let100 () Bool (= let99 let3))
(define-fun let101 () Int (ite let100 let98 let1))
(define-fun let102 () Int 16)
(define-fun let103 () (_ BitVec 1) ((_ extract 4 4) let4))
(define-fun let104 () Bool (= let103 let3))
(define-fun let105 () Int (ite let104 let102 let1))
(define-fun let106 () Int 8)
(define-fun let107 () (_ BitVec 1) ((_ extract 3 3) let4))
(define-fun let108 () Bool (= let107 let3))
(define-fun let109 () Int (ite let108 let106 let1))
(define-fun let110 () Int 4)
(define-fun let111 () (_ BitVec 1) ((_ extract 2 2) let4))
(define-fun let112 () Bool (= let111 let3))
(define-fun let113 () Int (ite let112 let110 let1))
(define-fun let114 () Int 2)
(define-fun let115 () (_ BitVec 1) ((_ extract 1 1) let4))
(define-fun let116 () Bool (= let115 let3))
(define-fun let117 () Int (ite let116 let114 let1))
(define-fun let118 () (_ BitVec 1) ((_ extract 0 0) let4))
(define-fun let119 () Bool (= let118 let3))
(define-fun let120 () Int (ite let119 let2 let1))
(define-fun let121 () Int (+ let120 let117 let113 let109 let105 let101 let97 let93 let89 let85 let81 let77))
(define-fun let122 () Int (- let121))
(define-fun let123 () Int fresh_pf1_div_r)
(define-fun let124 () Int (+ let123 let122 let73))
(define-fun let125 () Int (* let67 let73))
(define-fun let126 () Int fresh_pf39_cmp_bit11)
(define-fun let127 () Int (* let126 let74))
(define-fun let128 () Int fresh_pf38_cmp_bit10)
(define-fun let129 () Int (* let128 let78))
(define-fun let130 () Int fresh_pf37_cmp_bit9)
(define-fun let131 () Int (* let130 let82))
(define-fun let132 () Int fresh_pf36_cmp_bit8)
(define-fun let133 () Int (* let132 let86))
(define-fun let134 () Int fresh_pf35_cmp_bit7)
(define-fun let135 () Int (* let134 let90))
(define-fun let136 () Int fresh_pf34_cmp_bit6)
(define-fun let137 () Int (* let136 let94))
(define-fun let138 () Int fresh_pf33_cmp_bit5)
(define-fun let139 () Int (* let138 let98))
(define-fun let140 () Int fresh_pf32_cmp_bit4)
(define-fun let141 () Int (* let140 let102))
(define-fun let142 () Int fresh_pf31_cmp_bit3)
(define-fun let143 () Int (* let142 let106))
(define-fun let144 () Int fresh_pf30_cmp_bit2)
(define-fun let145 () Int (* let144 let110))
(define-fun let146 () Int fresh_pf29_cmp_bit1)
(define-fun let147 () Int (* let146 let114))
(define-fun let148 () Int fresh_pf28_cmp_bit0)
(define-fun let149 () Int (+ let148 let147 let145 let143 let141 let139 let137 let135 let133 let131 let129 let127 let125))
(define-fun let150 () Bool (= (mod (- let149 let124) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let151 () Int (* let67 let67))
(define-fun let152 () Bool (= (mod (- let151 let67) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let153 () Int (* let126 let126))
(define-fun let154 () Bool (= (mod (- let153 let126) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let155 () Int (* let128 let128))
(define-fun let156 () Bool (= (mod (- let155 let128) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let157 () Int (* let130 let130))
(define-fun let158 () Bool (= (mod (- let157 let130) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let159 () Int (* let132 let132))
(define-fun let160 () Bool (= (mod (- let159 let132) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let161 () Int (* let134 let134))
(define-fun let162 () Bool (= (mod (- let161 let134) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let163 () Int (* let136 let136))
(define-fun let164 () Bool (= (mod (- let163 let136) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let165 () Int (* let138 let138))
(define-fun let166 () Bool (= (mod (- let165 let138) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let167 () Int (* let140 let140))
(define-fun let168 () Bool (= (mod (- let167 let140) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let169 () Int (* let142 let142))
(define-fun let170 () Bool (= (mod (- let169 let142) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let171 () Int (* let144 let144))
(define-fun let172 () Bool (= (mod (- let171 let144) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let173 () Int (* let146 let146))
(define-fun let174 () Bool (= (mod (- let173 let146) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let175 () Int (* let148 let148))
(define-fun let176 () Bool (= (mod (- let175 let148) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let177 () Int 52435875175126190479447740508185965837690552500527637822603658699938581180418)
(define-fun let178 () Int fresh_pf0_div_q)
(define-fun let179 () Int (+ let178 let177))
(define-fun let180 () Int (* let68 let179))
(define-fun let181 () Bool (= (mod (- let180 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let182 () Int fresh_pf26_is_zero_inv)
(define-fun let183 () Int (* let182 let179))
(define-fun let184 () Bool (= (mod (- let183 let70) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let185 () Int (- let123))
(define-fun let186 () (_ BitVec 1) ((_ extract 11 11) let5))
(define-fun let187 () Bool (= let186 let3))
(define-fun let188 () Int (ite let187 let74 let1))
(define-fun let189 () (_ BitVec 1) ((_ extract 10 10) let5))
(define-fun let190 () Bool (= let189 let3))
(define-fun let191 () Int (ite let190 let78 let1))
(define-fun let192 () (_ BitVec 1) ((_ extract 9 9) let5))
(define-fun let193 () Bool (= let192 let3))
(define-fun let194 () Int (ite let193 let82 let1))
(define-fun let195 () (_ BitVec 1) ((_ extract 8 8) let5))
(define-fun let196 () Bool (= let195 let3))
(define-fun let197 () Int (ite let196 let86 let1))
(define-fun let198 () (_ BitVec 1) ((_ extract 7 7) let5))
(define-fun let199 () Bool (= let198 let3))
(define-fun let200 () Int (ite let199 let90 let1))
(define-fun let201 () (_ BitVec 1) ((_ extract 6 6) let5))
(define-fun let202 () Bool (= let201 let3))
(define-fun let203 () Int (ite let202 let94 let1))
(define-fun let204 () (_ BitVec 1) ((_ extract 5 5) let5))
(define-fun let205 () Bool (= let204 let3))
(define-fun let206 () Int (ite let205 let98 let1))
(define-fun let207 () (_ BitVec 1) ((_ extract 4 4) let5))
(define-fun let208 () Bool (= let207 let3))
(define-fun let209 () Int (ite let208 let102 let1))
(define-fun let210 () (_ BitVec 1) ((_ extract 3 3) let5))
(define-fun let211 () Bool (= let210 let3))
(define-fun let212 () Int (ite let211 let106 let1))
(define-fun let213 () (_ BitVec 1) ((_ extract 2 2) let5))
(define-fun let214 () Bool (= let213 let3))
(define-fun let215 () Int (ite let214 let110 let1))
(define-fun let216 () (_ BitVec 1) ((_ extract 1 1) let5))
(define-fun let217 () Bool (= let216 let3))
(define-fun let218 () Int (ite let217 let114 let1))
(define-fun let219 () (_ BitVec 1) ((_ extract 0 0) let5))
(define-fun let220 () Bool (= let219 let3))
(define-fun let221 () Int (ite let220 let2 let1))
(define-fun let222 () Int (+ let221 let218 let215 let212 let209 let206 let203 let200 let197 let194 let191 let188))
(define-fun let223 () Int (+ let222 let185))
(define-fun let224 () Int (* let178 let121))
(define-fun let225 () Bool (= (mod (- let224 let223) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let226 () Int fresh_pf25_div_r_bit11)
(define-fun let227 () Int (* let226 let74))
(define-fun let228 () Int fresh_pf24_div_r_bit10)
(define-fun let229 () Int (* let228 let78))
(define-fun let230 () Int fresh_pf23_div_r_bit9)
(define-fun let231 () Int (* let230 let82))
(define-fun let232 () Int fresh_pf22_div_r_bit8)
(define-fun let233 () Int (* let232 let86))
(define-fun let234 () Int fresh_pf21_div_r_bit7)
(define-fun let235 () Int (* let234 let90))
(define-fun let236 () Int fresh_pf20_div_r_bit6)
(define-fun let237 () Int (* let236 let94))
(define-fun let238 () Int fresh_pf19_div_r_bit5)
(define-fun let239 () Int (* let238 let98))
(define-fun let240 () Int fresh_pf18_div_r_bit4)
(define-fun let241 () Int (* let240 let102))
(define-fun let242 () Int fresh_pf17_div_r_bit3)
(define-fun let243 () Int (* let242 let106))
(define-fun let244 () Int fresh_pf16_div_r_bit2)
(define-fun let245 () Int (* let244 let110))
(define-fun let246 () Int fresh_pf15_div_r_bit1)
(define-fun let247 () Int (* let246 let114))
(define-fun let248 () Int fresh_pf14_div_r_bit0)
(define-fun let249 () Int (+ let248 let247 let245 let243 let241 let239 let237 let235 let233 let231 let229 let227))
(define-fun let250 () Bool (= (mod (- let249 let123) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let251 () Int (* let226 let226))
(define-fun let252 () Bool (= (mod (- let251 let226) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let253 () Int (* let228 let228))
(define-fun let254 () Bool (= (mod (- let253 let228) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let255 () Int (* let230 let230))
(define-fun let256 () Bool (= (mod (- let255 let230) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let257 () Int (* let232 let232))
(define-fun let258 () Bool (= (mod (- let257 let232) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let259 () Int (* let234 let234))
(define-fun let260 () Bool (= (mod (- let259 let234) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let261 () Int (* let236 let236))
(define-fun let262 () Bool (= (mod (- let261 let236) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let263 () Int (* let238 let238))
(define-fun let264 () Bool (= (mod (- let263 let238) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let265 () Int (* let240 let240))
(define-fun let266 () Bool (= (mod (- let265 let240) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let267 () Int (* let242 let242))
(define-fun let268 () Bool (= (mod (- let267 let242) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let269 () Int (* let244 let244))
(define-fun let270 () Bool (= (mod (- let269 let244) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let271 () Int (* let246 let246))
(define-fun let272 () Bool (= (mod (- let271 let246) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let273 () Int (* let248 let248))
(define-fun let274 () Bool (= (mod (- let273 let248) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let275 () Int (* let0 let74))
(define-fun let276 () Int (* let11 let78))
(define-fun let277 () Int (* let16 let82))
(define-fun let278 () Int (* let21 let86))
(define-fun let279 () Int (* let26 let90))
(define-fun let280 () Int (* let31 let94))
(define-fun let281 () Int (* let36 let98))
(define-fun let282 () Int (* let41 let102))
(define-fun let283 () Int (* let46 let106))
(define-fun let284 () Int (* let51 let110))
(define-fun let285 () Int (* let56 let114))
(define-fun let286 () Int (+ let61 let285 let284 let283 let282 let281 let280 let279 let278 let277 let276 let275))
(define-fun let287 () Bool (= (mod (- let286 let178) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let288 () Int (* let0 let0))
(define-fun let289 () Bool (= (mod (- let288 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let290 () Int (* let11 let11))
(define-fun let291 () Bool (= (mod (- let290 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let292 () Int (* let16 let16))
(define-fun let293 () Bool (= (mod (- let292 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let294 () Int (* let21 let21))
(define-fun let295 () Bool (= (mod (- let294 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let296 () Int (* let26 let26))
(define-fun let297 () Bool (= (mod (- let296 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let298 () Int (* let31 let31))
(define-fun let299 () Bool (= (mod (- let298 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let300 () Int (* let36 let36))
(define-fun let301 () Bool (= (mod (- let300 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let302 () Int (* let41 let41))
(define-fun let303 () Bool (= (mod (- let302 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let304 () Int (* let46 let46))
(define-fun let305 () Bool (= (mod (- let304 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let306 () Int (* let51 let51))
(define-fun let307 () Bool (= (mod (- let306 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let308 () Int (* let56 let56))
(define-fun let309 () Bool (= (mod (- let308 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let310 () Int (* let61 let61))
(define-fun let311 () Bool (= (mod (- let310 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let312 () Bool (and let311 let309 let307 let305 let303 let301 let299 let297 let295 let293 let291 let289 let287 let274 let272 let270 let268 let266 let264 let262 let260 let258 let256 let254 let252 let250 let225 let184 let181 let176 let174 let172 let170 let168 let166 let164 let162 let160 let158 let156 let154 let152 let150 let72))
(define-fun let313 () Bool (=> let312 let66))
(define-fun let314 () Bool (not let313))
(define-fun let61!p () (Poly Int) (PConst fresh_pf2_div_q_bit0))
(define-fun let310!p () (Poly Int) (PMul let61!p let61!p))
(define-fun let56!p () (Poly Int) (PConst fresh_pf3_div_q_bit1))
(define-fun let308!p () (Poly Int) (PMul let56!p let56!p))
(define-fun let51!p () (Poly Int) (PConst fresh_pf4_div_q_bit2))
(define-fun let306!p () (Poly Int) (PMul let51!p let51!p))
(define-fun let46!p () (Poly Int) (PConst fresh_pf5_div_q_bit3))
(define-fun let304!p () (Poly Int) (PMul let46!p let46!p))
(define-fun let41!p () (Poly Int) (PConst fresh_pf6_div_q_bit4))
(define-fun let302!p () (Poly Int) (PMul let41!p let41!p))
(define-fun let36!p () (Poly Int) (PConst fresh_pf7_div_q_bit5))
(define-fun let300!p () (Poly Int) (PMul let36!p let36!p))
(define-fun let31!p () (Poly Int) (PConst fresh_pf8_div_q_bit6))
(define-fun let298!p () (Poly Int) (PMul let31!p let31!p))
(define-fun let26!p () (Poly Int) (PConst fresh_pf9_div_q_bit7))
(define-fun let296!p () (Poly Int) (PMul let26!p let26!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf10_div_q_bit8))
(define-fun let294!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf11_div_q_bit9))
(define-fun let292!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let11!p () (Poly Int) (PConst fresh_pf12_div_q_bit10))
(define-fun let290!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf13_div_q_bit11))
(define-fun let288!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let114!p () (Poly Int) (PConst 2))
(define-fun let285!p () (Poly Int) (PMul let56!p let114!p))
(define-fun let110!p () (Poly Int) (PConst 4))
(define-fun let284!p () (Poly Int) (PMul let51!p let110!p))
(define-fun let106!p () (Poly Int) (PConst 8))
(define-fun let283!p () (Poly Int) (PMul let46!p let106!p))
(define-fun let102!p () (Poly Int) (PConst 16))
(define-fun let282!p () (Poly Int) (PMul let41!p let102!p))
(define-fun let98!p () (Poly Int) (PConst 32))
(define-fun let281!p () (Poly Int) (PMul let36!p let98!p))
(define-fun let94!p () (Poly Int) (PConst 64))
(define-fun let280!p () (Poly Int) (PMul let31!p let94!p))
(define-fun let90!p () (Poly Int) (PConst 128))
(define-fun let279!p () (Poly Int) (PMul let26!p let90!p))
(define-fun let86!p () (Poly Int) (PConst 256))
(define-fun let278!p () (Poly Int) (PMul let21!p let86!p))
(define-fun let82!p () (Poly Int) (PConst 512))
(define-fun let277!p () (Poly Int) (PMul let16!p let82!p))
(define-fun let78!p () (Poly Int) (PConst 1024))
(define-fun let276!p () (Poly Int) (PMul let11!p let78!p))
(define-fun let74!p () (Poly Int) (PConst 2048))
(define-fun let275!p () (Poly Int) (PMul let0!p let74!p))
(define-fun let286!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let61!p let285!p) let284!p) let283!p) let282!p) let281!p) let280!p) let279!p) let278!p) let277!p) let276!p) let275!p))
(define-fun let178!p () (Poly Int) (PConst fresh_pf0_div_q))
(define-fun let248!p () (Poly Int) (PConst fresh_pf14_div_r_bit0))
(define-fun let273!p () (Poly Int) (PMul let248!p let248!p))
(define-fun let246!p () (Poly Int) (PConst fresh_pf15_div_r_bit1))
(define-fun let271!p () (Poly Int) (PMul let246!p let246!p))
(define-fun let244!p () (Poly Int) (PConst fresh_pf16_div_r_bit2))
(define-fun let269!p () (Poly Int) (PMul let244!p let244!p))
(define-fun let242!p () (Poly Int) (PConst fresh_pf17_div_r_bit3))
(define-fun let267!p () (Poly Int) (PMul let242!p let242!p))
(define-fun let240!p () (Poly Int) (PConst fresh_pf18_div_r_bit4))
(define-fun let265!p () (Poly Int) (PMul let240!p let240!p))
(define-fun let238!p () (Poly Int) (PConst fresh_pf19_div_r_bit5))
(define-fun let263!p () (Poly Int) (PMul let238!p let238!p))
(define-fun let236!p () (Poly Int) (PConst fresh_pf20_div_r_bit6))
(define-fun let261!p () (Poly Int) (PMul let236!p let236!p))
(define-fun let234!p () (Poly Int) (PConst fresh_pf21_div_r_bit7))
(define-fun let259!p () (Poly Int) (PMul let234!p let234!p))
(define-fun let232!p () (Poly Int) (PConst fresh_pf22_div_r_bit8))
(define-fun let257!p () (Poly Int) (PMul let232!p let232!p))
(define-fun let230!p () (Poly Int) (PConst fresh_pf23_div_r_bit9))
(define-fun let255!p () (Poly Int) (PMul let230!p let230!p))
(define-fun let228!p () (Poly Int) (PConst fresh_pf24_div_r_bit10))
(define-fun let253!p () (Poly Int) (PMul let228!p let228!p))
(define-fun let226!p () (Poly Int) (PConst fresh_pf25_div_r_bit11))
(define-fun let251!p () (Poly Int) (PMul let226!p let226!p))
(define-fun let247!p () (Poly Int) (PMul let246!p let114!p))
(define-fun let245!p () (Poly Int) (PMul let244!p let110!p))
(define-fun let243!p () (Poly Int) (PMul let242!p let106!p))
(define-fun let241!p () (Poly Int) (PMul let240!p let102!p))
(define-fun let239!p () (Poly Int) (PMul let238!p let98!p))
(define-fun let237!p () (Poly Int) (PMul let236!p let94!p))
(define-fun let235!p () (Poly Int) (PMul let234!p let90!p))
(define-fun let233!p () (Poly Int) (PMul let232!p let86!p))
(define-fun let231!p () (Poly Int) (PMul let230!p let82!p))
(define-fun let229!p () (Poly Int) (PMul let228!p let78!p))
(define-fun let227!p () (Poly Int) (PMul let226!p let74!p))
(define-fun let249!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let248!p let247!p) let245!p) let243!p) let241!p) let239!p) let237!p) let235!p) let233!p) let231!p) let229!p) let227!p))
(define-fun let123!p () (Poly Int) (PConst fresh_pf1_div_r))
(define-fun let2!p () (Poly Int) (PConst 1))
(define-fun let1!p () (Poly Int) (PConst 0))
(define-fun let120!p () (Poly Int) (PAdd (PMul (PConst sel_1) let2!p) (PMul (PSub (PConst 1) (PConst sel_1)) let1!p)))
(define-fun let117!p () (Poly Int) (PAdd (PMul (PConst sel_2) let114!p) (PMul (PSub (PConst 1) (PConst sel_2)) let1!p)))
(define-fun let113!p () (Poly Int) (PAdd (PMul (PConst sel_3) let110!p) (PMul (PSub (PConst 1) (PConst sel_3)) let1!p)))
(define-fun let109!p () (Poly Int) (PAdd (PMul (PConst sel_4) let106!p) (PMul (PSub (PConst 1) (PConst sel_4)) let1!p)))
(define-fun let105!p () (Poly Int) (PAdd (PMul (PConst sel_5) let102!p) (PMul (PSub (PConst 1) (PConst sel_5)) let1!p)))
(define-fun let101!p () (Poly Int) (PAdd (PMul (PConst sel_6) let98!p) (PMul (PSub (PConst 1) (PConst sel_6)) let1!p)))
(define-fun let97!p () (Poly Int) (PAdd (PMul (PConst sel_7) let94!p) (PMul (PSub (PConst 1) (PConst sel_7)) let1!p)))
(define-fun let93!p () (Poly Int) (PAdd (PMul (PConst sel_8) let90!p) (PMul (PSub (PConst 1) (PConst sel_8)) let1!p)))
(define-fun let89!p () (Poly Int) (PAdd (PMul (PConst sel_9) let86!p) (PMul (PSub (PConst 1) (PConst sel_9)) let1!p)))
(define-fun let85!p () (Poly Int) (PAdd (PMul (PConst sel_10) let82!p) (PMul (PSub (PConst 1) (PConst sel_10)) let1!p)))
(define-fun let81!p () (Poly Int) (PAdd (PMul (PConst sel_11) let78!p) (PMul (PSub (PConst 1) (PConst sel_11)) let1!p)))
(define-fun let77!p () (Poly Int) (PAdd (PMul (PConst sel_12) let74!p) (PMul (PSub (PConst 1) (PConst sel_12)) let1!p)))
(define-fun let121!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let120!p let117!p) let113!p) let109!p) let105!p) let101!p) let97!p) let93!p) let89!p) let85!p) let81!p) let77!p))
(define-fun let224!p () (Poly Int) (PMul let178!p let121!p))
(define-fun let221!p () (Poly Int) (PAdd (PMul (PConst sel_13) let2!p) (PMul (PSub (PConst 1) (PConst sel_13)) let1!p)))
(define-fun let218!p () (Poly Int) (PAdd (PMul (PConst sel_14) let114!p) (PMul (PSub (PConst 1) (PConst sel_14)) let1!p)))
(define-fun let215!p () (Poly Int) (PAdd (PMul (PConst sel_15) let110!p) (PMul (PSub (PConst 1) (PConst sel_15)) let1!p)))
(define-fun let212!p () (Poly Int) (PAdd (PMul (PConst sel_16) let106!p) (PMul (PSub (PConst 1) (PConst sel_16)) let1!p)))
(define-fun let209!p () (Poly Int) (PAdd (PMul (PConst sel_17) let102!p) (PMul (PSub (PConst 1) (PConst sel_17)) let1!p)))
(define-fun let206!p () (Poly Int) (PAdd (PMul (PConst sel_18) let98!p) (PMul (PSub (PConst 1) (PConst sel_18)) let1!p)))
(define-fun let203!p () (Poly Int) (PAdd (PMul (PConst sel_19) let94!p) (PMul (PSub (PConst 1) (PConst sel_19)) let1!p)))
(define-fun let200!p () (Poly Int) (PAdd (PMul (PConst sel_20) let90!p) (PMul (PSub (PConst 1) (PConst sel_20)) let1!p)))
(define-fun let197!p () (Poly Int) (PAdd (PMul (PConst sel_21) let86!p) (PMul (PSub (PConst 1) (PConst sel_21)) let1!p)))
(define-fun let194!p () (Poly Int) (PAdd (PMul (PConst sel_22) let82!p) (PMul (PSub (PConst 1) (PConst sel_22)) let1!p)))
(define-fun let191!p () (Poly Int) (PAdd (PMul (PConst sel_23) let78!p) (PMul (PSub (PConst 1) (PConst sel_23)) let1!p)))
(define-fun let188!p () (Poly Int) (PAdd (PMul (PConst sel_24) let74!p) (PMul (PSub (PConst 1) (PConst sel_24)) let1!p)))
(define-fun let222!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let221!p let218!p) let215!p) let212!p) let209!p) let206!p) let203!p) let200!p) let197!p) let194!p) let191!p) let188!p))
(define-fun let185!p () (Poly Int) (PNeg let123!p))
(define-fun let223!p () (Poly Int) (PAdd let222!p let185!p))
(define-fun let182!p () (Poly Int) (PConst fresh_pf26_is_zero_inv))
(define-fun let177!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581180418))
(define-fun let179!p () (Poly Int) (PAdd let178!p let177!p))
(define-fun let183!p () (Poly Int) (PMul let182!p let179!p))
(define-fun let68!p () (Poly Int) (PConst fresh_pf27_is_zero))
(define-fun let69!p () (Poly Int) (PNeg let68!p))
(define-fun let70!p () (Poly Int) (PAdd let69!p let2!p))
(define-fun let180!p () (Poly Int) (PMul let68!p let179!p))
(define-fun let148!p () (Poly Int) (PConst fresh_pf28_cmp_bit0))
(define-fun let175!p () (Poly Int) (PMul let148!p let148!p))
(define-fun let146!p () (Poly Int) (PConst fresh_pf29_cmp_bit1))
(define-fun let173!p () (Poly Int) (PMul let146!p let146!p))
(define-fun let144!p () (Poly Int) (PConst fresh_pf30_cmp_bit2))
(define-fun let171!p () (Poly Int) (PMul let144!p let144!p))
(define-fun let142!p () (Poly Int) (PConst fresh_pf31_cmp_bit3))
(define-fun let169!p () (Poly Int) (PMul let142!p let142!p))
(define-fun let140!p () (Poly Int) (PConst fresh_pf32_cmp_bit4))
(define-fun let167!p () (Poly Int) (PMul let140!p let140!p))
(define-fun let138!p () (Poly Int) (PConst fresh_pf33_cmp_bit5))
(define-fun let165!p () (Poly Int) (PMul let138!p let138!p))
(define-fun let136!p () (Poly Int) (PConst fresh_pf34_cmp_bit6))
(define-fun let163!p () (Poly Int) (PMul let136!p let136!p))
(define-fun let134!p () (Poly Int) (PConst fresh_pf35_cmp_bit7))
(define-fun let161!p () (Poly Int) (PMul let134!p let134!p))
(define-fun let132!p () (Poly Int) (PConst fresh_pf36_cmp_bit8))
(define-fun let159!p () (Poly Int) (PMul let132!p let132!p))
(define-fun let130!p () (Poly Int) (PConst fresh_pf37_cmp_bit9))
(define-fun let157!p () (Poly Int) (PMul let130!p let130!p))
(define-fun let128!p () (Poly Int) (PConst fresh_pf38_cmp_bit10))
(define-fun let155!p () (Poly Int) (PMul let128!p let128!p))
(define-fun let126!p () (Poly Int) (PConst fresh_pf39_cmp_bit11))
(define-fun let153!p () (Poly Int) (PMul let126!p let126!p))
(define-fun let67!p () (Poly Int) (PConst fresh_pf40_cmp_bit12))
(define-fun let151!p () (Poly Int) (PMul let67!p let67!p))
(define-fun let147!p () (Poly Int) (PMul let146!p let114!p))
(define-fun let145!p () (Poly Int) (PMul let144!p let110!p))
(define-fun let143!p () (Poly Int) (PMul let142!p let106!p))
(define-fun let141!p () (Poly Int) (PMul let140!p let102!p))
(define-fun let139!p () (Poly Int) (PMul let138!p let98!p))
(define-fun let137!p () (Poly Int) (PMul let136!p let94!p))
(define-fun let135!p () (Poly Int) (PMul let134!p let90!p))
(define-fun let133!p () (Poly Int) (PMul let132!p let86!p))
(define-fun let131!p () (Poly Int) (PMul let130!p let82!p))
(define-fun let129!p () (Poly Int) (PMul let128!p let78!p))
(define-fun let127!p () (Poly Int) (PMul let126!p let74!p))
(define-fun let73!p () (Poly Int) (PConst 4096))
(define-fun let125!p () (Poly Int) (PMul let67!p let73!p))
(define-fun let149!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let148!p let147!p) let145!p) let143!p) let141!p) let139!p) let137!p) let135!p) let133!p) let131!p) let129!p) let127!p) let125!p))
(define-fun let122!p () (Poly Int) (PNeg let121!p))
(define-fun let124!p () (Poly Int) (PAdd (PAdd let123!p let122!p) let73!p))
(define-fun let71!p () (Poly Int) (PMul let70!p let67!p))
; native part
(assert (>= fresh_pf13_div_q_bit11 0)) ; native 0
(assert (< fresh_pf13_div_q_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf12_div_q_bit10 0)) ; native 2
(assert (< fresh_pf12_div_q_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf11_div_q_bit9 0)) ; native 4
(assert (< fresh_pf11_div_q_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf10_div_q_bit8 0)) ; native 6
(assert (< fresh_pf10_div_q_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf9_div_q_bit7 0)) ; native 8
(assert (< fresh_pf9_div_q_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf8_div_q_bit6 0)) ; native 10
(assert (< fresh_pf8_div_q_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf7_div_q_bit5 0)) ; native 12
(assert (< fresh_pf7_div_q_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf6_div_q_bit4 0)) ; native 14
(assert (< fresh_pf6_div_q_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf5_div_q_bit3 0)) ; native 16
(assert (< fresh_pf5_div_q_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf4_div_q_bit2 0)) ; native 18
(assert (< fresh_pf4_div_q_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf3_div_q_bit1 0)) ; native 20
(assert (< fresh_pf3_div_q_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf2_div_q_bit0 0)) ; native 22
(assert (< fresh_pf2_div_q_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf40_cmp_bit12 0)) ; native 24
(assert (< fresh_pf40_cmp_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf27_is_zero 0)) ; native 26
(assert (< fresh_pf27_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf1_div_r 0)) ; native 28
(assert (< fresh_pf1_div_r 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf39_cmp_bit11 0)) ; native 30
(assert (< fresh_pf39_cmp_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf38_cmp_bit10 0)) ; native 32
(assert (< fresh_pf38_cmp_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf37_cmp_bit9 0)) ; native 34
(assert (< fresh_pf37_cmp_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf36_cmp_bit8 0)) ; native 36
(assert (< fresh_pf36_cmp_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf35_cmp_bit7 0)) ; native 38
(assert (< fresh_pf35_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= fresh_pf34_cmp_bit6 0)) ; native 40
(assert (< fresh_pf34_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= fresh_pf33_cmp_bit5 0)) ; native 42
(assert (< fresh_pf33_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= fresh_pf32_cmp_bit4 0)) ; native 44
(assert (< fresh_pf32_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= fresh_pf31_cmp_bit3 0)) ; native 46
(assert (< fresh_pf31_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= fresh_pf30_cmp_bit2 0)) ; native 48
(assert (< fresh_pf30_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= fresh_pf29_cmp_bit1 0)) ; native 50
(assert (< fresh_pf29_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= fresh_pf28_cmp_bit0 0)) ; native 52
(assert (< fresh_pf28_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= fresh_pf0_div_q 0)) ; native 54
(assert (< fresh_pf0_div_q 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= fresh_pf26_is_zero_inv 0)) ; native 56
(assert (< fresh_pf26_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= fresh_pf25_div_r_bit11 0)) ; native 58
(assert (< fresh_pf25_div_r_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= fresh_pf24_div_r_bit10 0)) ; native 60
(assert (< fresh_pf24_div_r_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= fresh_pf23_div_r_bit9 0)) ; native 62
(assert (< fresh_pf23_div_r_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= fresh_pf22_div_r_bit8 0)) ; native 64
(assert (< fresh_pf22_div_r_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= fresh_pf21_div_r_bit7 0)) ; native 66
(assert (< fresh_pf21_div_r_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= fresh_pf20_div_r_bit6 0)) ; native 68
(assert (< fresh_pf20_div_r_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= fresh_pf19_div_r_bit5 0)) ; native 70
(assert (< fresh_pf19_div_r_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= fresh_pf18_div_r_bit4 0)) ; native 72
(assert (< fresh_pf18_div_r_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= fresh_pf17_div_r_bit3 0)) ; native 74
(assert (< fresh_pf17_div_r_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert (>= fresh_pf16_div_r_bit2 0)) ; native 76
(assert (< fresh_pf16_div_r_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 77
(assert (>= fresh_pf15_div_r_bit1 0)) ; native 78
(assert (< fresh_pf15_div_r_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 79
(assert (>= fresh_pf14_div_r_bit0 0)) ; native 80
(assert (< fresh_pf14_div_r_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 81
(assert let311) ; native 82
(assert let309) ; native 83
(assert let307) ; native 84
(assert let305) ; native 85
(assert let303) ; native 86
(assert let301) ; native 87
(assert let299) ; native 88
(assert let297) ; native 89
(assert let295) ; native 90
(assert let293) ; native 91
(assert let291) ; native 92
(assert let289) ; native 93
(assert let287) ; native 94
(assert let274) ; native 95
(assert let272) ; native 96
(assert let270) ; native 97
(assert let268) ; native 98
(assert let266) ; native 99
(assert let264) ; native 100
(assert let262) ; native 101
(assert let260) ; native 102
(assert let258) ; native 103
(assert let256) ; native 104
(assert let254) ; native 105
(assert let252) ; native 106
(assert let250) ; native 107
(assert let225) ; native 108
(assert let184) ; native 109
(assert let181) ; native 110
(assert let176) ; native 111
(assert let174) ; native 112
(assert let172) ; native 113
(assert let170) ; native 114
(assert let168) ; native 115
(assert let166) ; native 116
(assert let164) ; native 117
(assert let162) ; native 118
(assert let160) ; native 119
(assert let158) ; native 120
(assert let156) ; native 121
(assert let154) ; native 122
(assert let152) ; native 123
(assert let150) ; native 124
(assert let72) ; native 125
(assert (not let66)) ; native 126
; selector definitions
(assert (= sel_1 (ite let119 1 0))) ; def sel_1
(assert (= sel_2 (ite let116 1 0))) ; def sel_2
(assert (= sel_3 (ite let112 1 0))) ; def sel_3
(assert (= sel_4 (ite let108 1 0))) ; def sel_4
(assert (= sel_5 (ite let104 1 0))) ; def sel_5
(assert (= sel_6 (ite let100 1 0))) ; def sel_6
(assert (= sel_7 (ite let96 1 0))) ; def sel_7
(assert (= sel_8 (ite let92 1 0))) ; def sel_8
(assert (= sel_9 (ite let88 1 0))) ; def sel_9
(assert (= sel_10 (ite let84 1 0))) ; def sel_10
(assert (= sel_11 (ite let80 1 0))) ; def sel_11
(assert (= sel_12 (ite let76 1 0))) ; def sel_12
(assert (= sel_13 (ite let220 1 0))) ; def sel_13
(assert (= sel_14 (ite let217 1 0))) ; def sel_14
(assert (= sel_15 (ite let214 1 0))) ; def sel_15
(assert (= sel_16 (ite let211 1 0))) ; def sel_16
(assert (= sel_17 (ite let208 1 0))) ; def sel_17
(assert (= sel_18 (ite let205 1 0))) ; def sel_18
(assert (= sel_19 (ite let202 1 0))) ; def sel_19
(assert (= sel_20 (ite let199 1 0))) ; def sel_20
(assert (= sel_21 (ite let196 1 0))) ; def sel_21
(assert (= sel_22 (ite let193 1 0))) ; def sel_22
(assert (= sel_23 (ite let190 1 0))) ; def sel_23
(assert (= sel_24 (ite let187 1 0))) ; def sel_24
; algebraic part
(assert (eqmodP1 let310!p let61!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 82
(assert (eqmodP1 let308!p let56!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 83
(assert (eqmodP1 let306!p let51!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 84
(assert (eqmodP1 let304!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 85
(assert (eqmodP1 let302!p let41!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 86
(assert (eqmodP1 let300!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 87
(assert (eqmodP1 let298!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 88
(assert (eqmodP1 let296!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 89
(assert (eqmodP1 let294!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 90
(assert (eqmodP1 let292!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 91
(assert (eqmodP1 let290!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 92
(assert (eqmodP1 let288!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 93
(assert (eqmodP1 let286!p let178!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 94
(assert (eqmodP1 let273!p let248!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 95
(assert (eqmodP1 let271!p let246!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 96
(assert (eqmodP1 let269!p let244!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 97
(assert (eqmodP1 let267!p let242!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 98
(assert (eqmodP1 let265!p let240!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 99
(assert (eqmodP1 let263!p let238!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 100
(assert (eqmodP1 let261!p let236!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 101
(assert (eqmodP1 let259!p let234!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 102
(assert (eqmodP1 let257!p let232!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 103
(assert (eqmodP1 let255!p let230!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 104
(assert (eqmodP1 let253!p let228!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 105
(assert (eqmodP1 let251!p let226!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 106
(assert (eqmodP1 let249!p let123!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 107
(assert (eqmodP1 let224!p let223!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 108
(assert (eqmodP1 let183!p let70!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 109
(assert (eqmodP1 let180!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 110
(assert (eqmodP1 let175!p let148!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 111
(assert (eqmodP1 let173!p let146!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 112
(assert (eqmodP1 let171!p let144!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 113
(assert (eqmodP1 let169!p let142!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 114
(assert (eqmodP1 let167!p let140!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 115
(assert (eqmodP1 let165!p let138!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 116
(assert (eqmodP1 let163!p let136!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 117
(assert (eqmodP1 let161!p let134!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 118
(assert (eqmodP1 let159!p let132!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 119
(assert (eqmodP1 let157!p let130!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 120
(assert (eqmodP1 let155!p let128!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 121
(assert (eqmodP1 let153!p let126!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 122
(assert (eqmodP1 let151!p let67!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 123
(assert (eqmodP1 let149!p let124!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 124
(assert (eqmodP1 let71!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 125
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
(check-sat)
(exit)
