; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvudiv_13.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 47/47/47/47 disj 0/0/0/0 neg 1/0/1/0 other 88/0/88/0; selectors 26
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
(declare-fun fresh_pf14_div_q_bit12 () Int)
(declare-fun b () (_ BitVec 13))
(declare-fun a () (_ BitVec 13))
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
(declare-fun fresh_pf43_cmp_bit13 () Int)
(declare-fun fresh_pf29_is_zero () Int)
(declare-fun fresh_pf1_div_r () Int)
(declare-fun fresh_pf42_cmp_bit12 () Int)
(declare-fun fresh_pf41_cmp_bit11 () Int)
(declare-fun fresh_pf40_cmp_bit10 () Int)
(declare-fun fresh_pf39_cmp_bit9 () Int)
(declare-fun fresh_pf38_cmp_bit8 () Int)
(declare-fun fresh_pf37_cmp_bit7 () Int)
(declare-fun fresh_pf36_cmp_bit6 () Int)
(declare-fun fresh_pf35_cmp_bit5 () Int)
(declare-fun fresh_pf34_cmp_bit4 () Int)
(declare-fun fresh_pf33_cmp_bit3 () Int)
(declare-fun fresh_pf32_cmp_bit2 () Int)
(declare-fun fresh_pf31_cmp_bit1 () Int)
(declare-fun fresh_pf30_cmp_bit0 () Int)
(declare-fun fresh_pf0_div_q () Int)
(declare-fun fresh_pf28_is_zero_inv () Int)
(declare-fun fresh_pf27_div_r_bit12 () Int)
(declare-fun fresh_pf26_div_r_bit11 () Int)
(declare-fun fresh_pf25_div_r_bit10 () Int)
(declare-fun fresh_pf24_div_r_bit9 () Int)
(declare-fun fresh_pf23_div_r_bit8 () Int)
(declare-fun fresh_pf22_div_r_bit7 () Int)
(declare-fun fresh_pf21_div_r_bit6 () Int)
(declare-fun fresh_pf20_div_r_bit5 () Int)
(declare-fun fresh_pf19_div_r_bit4 () Int)
(declare-fun fresh_pf18_div_r_bit3 () Int)
(declare-fun fresh_pf17_div_r_bit2 () Int)
(declare-fun fresh_pf16_div_r_bit1 () Int)
(declare-fun fresh_pf15_div_r_bit0 () Int)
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
(define-fun let0 () Int fresh_pf14_div_q_bit12)
(define-fun let1 () Int 0)
(define-fun let2 () Int 1)
(define-fun let3 () (_ BitVec 1) #b1)
(define-fun let4 () (_ BitVec 13) b)
(define-fun let5 () (_ BitVec 13) a)
(define-fun let6 () (_ BitVec 13) (bvudiv let5 let4))
(define-fun let7 () (_ BitVec 1) ((_ extract 12 12) let6))
(define-fun let8 () Bool (= let7 let3))
(define-fun let9 () Int (ite let8 let2 let1))
(define-fun let10 () Bool (= (mod (- let9 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let11 () Int fresh_pf13_div_q_bit11)
(define-fun let12 () (_ BitVec 1) ((_ extract 11 11) let6))
(define-fun let13 () Bool (= let12 let3))
(define-fun let14 () Int (ite let13 let2 let1))
(define-fun let15 () Bool (= (mod (- let14 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Int fresh_pf12_div_q_bit10)
(define-fun let17 () (_ BitVec 1) ((_ extract 10 10) let6))
(define-fun let18 () Bool (= let17 let3))
(define-fun let19 () Int (ite let18 let2 let1))
(define-fun let20 () Bool (= (mod (- let19 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int fresh_pf11_div_q_bit9)
(define-fun let22 () (_ BitVec 1) ((_ extract 9 9) let6))
(define-fun let23 () Bool (= let22 let3))
(define-fun let24 () Int (ite let23 let2 let1))
(define-fun let25 () Bool (= (mod (- let24 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Int fresh_pf10_div_q_bit8)
(define-fun let27 () (_ BitVec 1) ((_ extract 8 8) let6))
(define-fun let28 () Bool (= let27 let3))
(define-fun let29 () Int (ite let28 let2 let1))
(define-fun let30 () Bool (= (mod (- let29 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Int fresh_pf9_div_q_bit7)
(define-fun let32 () (_ BitVec 1) ((_ extract 7 7) let6))
(define-fun let33 () Bool (= let32 let3))
(define-fun let34 () Int (ite let33 let2 let1))
(define-fun let35 () Bool (= (mod (- let34 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let36 () Int fresh_pf8_div_q_bit6)
(define-fun let37 () (_ BitVec 1) ((_ extract 6 6) let6))
(define-fun let38 () Bool (= let37 let3))
(define-fun let39 () Int (ite let38 let2 let1))
(define-fun let40 () Bool (= (mod (- let39 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Int fresh_pf7_div_q_bit5)
(define-fun let42 () (_ BitVec 1) ((_ extract 5 5) let6))
(define-fun let43 () Bool (= let42 let3))
(define-fun let44 () Int (ite let43 let2 let1))
(define-fun let45 () Bool (= (mod (- let44 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Int fresh_pf6_div_q_bit4)
(define-fun let47 () (_ BitVec 1) ((_ extract 4 4) let6))
(define-fun let48 () Bool (= let47 let3))
(define-fun let49 () Int (ite let48 let2 let1))
(define-fun let50 () Bool (= (mod (- let49 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let51 () Int fresh_pf5_div_q_bit3)
(define-fun let52 () (_ BitVec 1) ((_ extract 3 3) let6))
(define-fun let53 () Bool (= let52 let3))
(define-fun let54 () Int (ite let53 let2 let1))
(define-fun let55 () Bool (= (mod (- let54 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let56 () Int fresh_pf4_div_q_bit2)
(define-fun let57 () (_ BitVec 1) ((_ extract 2 2) let6))
(define-fun let58 () Bool (= let57 let3))
(define-fun let59 () Int (ite let58 let2 let1))
(define-fun let60 () Bool (= (mod (- let59 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let61 () Int fresh_pf3_div_q_bit1)
(define-fun let62 () (_ BitVec 1) ((_ extract 1 1) let6))
(define-fun let63 () Bool (= let62 let3))
(define-fun let64 () Int (ite let63 let2 let1))
(define-fun let65 () Bool (= (mod (- let64 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let66 () Int fresh_pf2_div_q_bit0)
(define-fun let67 () (_ BitVec 1) ((_ extract 0 0) let6))
(define-fun let68 () Bool (= let67 let3))
(define-fun let69 () Int (ite let68 let2 let1))
(define-fun let70 () Bool (= (mod (- let69 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let71 () Bool (and let70 let65 let60 let55 let50 let45 let40 let35 let30 let25 let20 let15 let10))
(define-fun let72 () Int fresh_pf43_cmp_bit13)
(define-fun let73 () Int fresh_pf29_is_zero)
(define-fun let74 () Int (- let73))
(define-fun let75 () Int (+ let74 let2))
(define-fun let76 () Int (* let75 let72))
(define-fun let77 () Bool (= (mod (- let76 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let78 () Int 8192)
(define-fun let79 () Int 4096)
(define-fun let80 () (_ BitVec 1) ((_ extract 12 12) let4))
(define-fun let81 () Bool (= let80 let3))
(define-fun let82 () Int (ite let81 let79 let1))
(define-fun let83 () Int 2048)
(define-fun let84 () (_ BitVec 1) ((_ extract 11 11) let4))
(define-fun let85 () Bool (= let84 let3))
(define-fun let86 () Int (ite let85 let83 let1))
(define-fun let87 () Int 1024)
(define-fun let88 () (_ BitVec 1) ((_ extract 10 10) let4))
(define-fun let89 () Bool (= let88 let3))
(define-fun let90 () Int (ite let89 let87 let1))
(define-fun let91 () Int 512)
(define-fun let92 () (_ BitVec 1) ((_ extract 9 9) let4))
(define-fun let93 () Bool (= let92 let3))
(define-fun let94 () Int (ite let93 let91 let1))
(define-fun let95 () Int 256)
(define-fun let96 () (_ BitVec 1) ((_ extract 8 8) let4))
(define-fun let97 () Bool (= let96 let3))
(define-fun let98 () Int (ite let97 let95 let1))
(define-fun let99 () Int 128)
(define-fun let100 () (_ BitVec 1) ((_ extract 7 7) let4))
(define-fun let101 () Bool (= let100 let3))
(define-fun let102 () Int (ite let101 let99 let1))
(define-fun let103 () Int 64)
(define-fun let104 () (_ BitVec 1) ((_ extract 6 6) let4))
(define-fun let105 () Bool (= let104 let3))
(define-fun let106 () Int (ite let105 let103 let1))
(define-fun let107 () Int 32)
(define-fun let108 () (_ BitVec 1) ((_ extract 5 5) let4))
(define-fun let109 () Bool (= let108 let3))
(define-fun let110 () Int (ite let109 let107 let1))
(define-fun let111 () Int 16)
(define-fun let112 () (_ BitVec 1) ((_ extract 4 4) let4))
(define-fun let113 () Bool (= let112 let3))
(define-fun let114 () Int (ite let113 let111 let1))
(define-fun let115 () Int 8)
(define-fun let116 () (_ BitVec 1) ((_ extract 3 3) let4))
(define-fun let117 () Bool (= let116 let3))
(define-fun let118 () Int (ite let117 let115 let1))
(define-fun let119 () Int 4)
(define-fun let120 () (_ BitVec 1) ((_ extract 2 2) let4))
(define-fun let121 () Bool (= let120 let3))
(define-fun let122 () Int (ite let121 let119 let1))
(define-fun let123 () Int 2)
(define-fun let124 () (_ BitVec 1) ((_ extract 1 1) let4))
(define-fun let125 () Bool (= let124 let3))
(define-fun let126 () Int (ite let125 let123 let1))
(define-fun let127 () (_ BitVec 1) ((_ extract 0 0) let4))
(define-fun let128 () Bool (= let127 let3))
(define-fun let129 () Int (ite let128 let2 let1))
(define-fun let130 () Int (+ let129 let126 let122 let118 let114 let110 let106 let102 let98 let94 let90 let86 let82))
(define-fun let131 () Int (- let130))
(define-fun let132 () Int fresh_pf1_div_r)
(define-fun let133 () Int (+ let132 let131 let78))
(define-fun let134 () Int (* let72 let78))
(define-fun let135 () Int fresh_pf42_cmp_bit12)
(define-fun let136 () Int (* let135 let79))
(define-fun let137 () Int fresh_pf41_cmp_bit11)
(define-fun let138 () Int (* let137 let83))
(define-fun let139 () Int fresh_pf40_cmp_bit10)
(define-fun let140 () Int (* let139 let87))
(define-fun let141 () Int fresh_pf39_cmp_bit9)
(define-fun let142 () Int (* let141 let91))
(define-fun let143 () Int fresh_pf38_cmp_bit8)
(define-fun let144 () Int (* let143 let95))
(define-fun let145 () Int fresh_pf37_cmp_bit7)
(define-fun let146 () Int (* let145 let99))
(define-fun let147 () Int fresh_pf36_cmp_bit6)
(define-fun let148 () Int (* let147 let103))
(define-fun let149 () Int fresh_pf35_cmp_bit5)
(define-fun let150 () Int (* let149 let107))
(define-fun let151 () Int fresh_pf34_cmp_bit4)
(define-fun let152 () Int (* let151 let111))
(define-fun let153 () Int fresh_pf33_cmp_bit3)
(define-fun let154 () Int (* let153 let115))
(define-fun let155 () Int fresh_pf32_cmp_bit2)
(define-fun let156 () Int (* let155 let119))
(define-fun let157 () Int fresh_pf31_cmp_bit1)
(define-fun let158 () Int (* let157 let123))
(define-fun let159 () Int fresh_pf30_cmp_bit0)
(define-fun let160 () Int (+ let159 let158 let156 let154 let152 let150 let148 let146 let144 let142 let140 let138 let136 let134))
(define-fun let161 () Bool (= (mod (- let160 let133) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let162 () Int (* let72 let72))
(define-fun let163 () Bool (= (mod (- let162 let72) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let164 () Int (* let135 let135))
(define-fun let165 () Bool (= (mod (- let164 let135) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let166 () Int (* let137 let137))
(define-fun let167 () Bool (= (mod (- let166 let137) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let168 () Int (* let139 let139))
(define-fun let169 () Bool (= (mod (- let168 let139) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let170 () Int (* let141 let141))
(define-fun let171 () Bool (= (mod (- let170 let141) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let172 () Int (* let143 let143))
(define-fun let173 () Bool (= (mod (- let172 let143) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let174 () Int (* let145 let145))
(define-fun let175 () Bool (= (mod (- let174 let145) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let176 () Int (* let147 let147))
(define-fun let177 () Bool (= (mod (- let176 let147) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let178 () Int (* let149 let149))
(define-fun let179 () Bool (= (mod (- let178 let149) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let180 () Int (* let151 let151))
(define-fun let181 () Bool (= (mod (- let180 let151) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let182 () Int (* let153 let153))
(define-fun let183 () Bool (= (mod (- let182 let153) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let184 () Int (* let155 let155))
(define-fun let185 () Bool (= (mod (- let184 let155) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let186 () Int (* let157 let157))
(define-fun let187 () Bool (= (mod (- let186 let157) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let188 () Int (* let159 let159))
(define-fun let189 () Bool (= (mod (- let188 let159) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let190 () Int 52435875175126190479447740508185965837690552500527637822603658699938581176322)
(define-fun let191 () Int fresh_pf0_div_q)
(define-fun let192 () Int (+ let191 let190))
(define-fun let193 () Int (* let73 let192))
(define-fun let194 () Bool (= (mod (- let193 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let195 () Int fresh_pf28_is_zero_inv)
(define-fun let196 () Int (* let195 let192))
(define-fun let197 () Bool (= (mod (- let196 let75) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let198 () Int (- let132))
(define-fun let199 () (_ BitVec 1) ((_ extract 12 12) let5))
(define-fun let200 () Bool (= let199 let3))
(define-fun let201 () Int (ite let200 let79 let1))
(define-fun let202 () (_ BitVec 1) ((_ extract 11 11) let5))
(define-fun let203 () Bool (= let202 let3))
(define-fun let204 () Int (ite let203 let83 let1))
(define-fun let205 () (_ BitVec 1) ((_ extract 10 10) let5))
(define-fun let206 () Bool (= let205 let3))
(define-fun let207 () Int (ite let206 let87 let1))
(define-fun let208 () (_ BitVec 1) ((_ extract 9 9) let5))
(define-fun let209 () Bool (= let208 let3))
(define-fun let210 () Int (ite let209 let91 let1))
(define-fun let211 () (_ BitVec 1) ((_ extract 8 8) let5))
(define-fun let212 () Bool (= let211 let3))
(define-fun let213 () Int (ite let212 let95 let1))
(define-fun let214 () (_ BitVec 1) ((_ extract 7 7) let5))
(define-fun let215 () Bool (= let214 let3))
(define-fun let216 () Int (ite let215 let99 let1))
(define-fun let217 () (_ BitVec 1) ((_ extract 6 6) let5))
(define-fun let218 () Bool (= let217 let3))
(define-fun let219 () Int (ite let218 let103 let1))
(define-fun let220 () (_ BitVec 1) ((_ extract 5 5) let5))
(define-fun let221 () Bool (= let220 let3))
(define-fun let222 () Int (ite let221 let107 let1))
(define-fun let223 () (_ BitVec 1) ((_ extract 4 4) let5))
(define-fun let224 () Bool (= let223 let3))
(define-fun let225 () Int (ite let224 let111 let1))
(define-fun let226 () (_ BitVec 1) ((_ extract 3 3) let5))
(define-fun let227 () Bool (= let226 let3))
(define-fun let228 () Int (ite let227 let115 let1))
(define-fun let229 () (_ BitVec 1) ((_ extract 2 2) let5))
(define-fun let230 () Bool (= let229 let3))
(define-fun let231 () Int (ite let230 let119 let1))
(define-fun let232 () (_ BitVec 1) ((_ extract 1 1) let5))
(define-fun let233 () Bool (= let232 let3))
(define-fun let234 () Int (ite let233 let123 let1))
(define-fun let235 () (_ BitVec 1) ((_ extract 0 0) let5))
(define-fun let236 () Bool (= let235 let3))
(define-fun let237 () Int (ite let236 let2 let1))
(define-fun let238 () Int (+ let237 let234 let231 let228 let225 let222 let219 let216 let213 let210 let207 let204 let201))
(define-fun let239 () Int (+ let238 let198))
(define-fun let240 () Int (* let191 let130))
(define-fun let241 () Bool (= (mod (- let240 let239) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let242 () Int fresh_pf27_div_r_bit12)
(define-fun let243 () Int (* let242 let79))
(define-fun let244 () Int fresh_pf26_div_r_bit11)
(define-fun let245 () Int (* let244 let83))
(define-fun let246 () Int fresh_pf25_div_r_bit10)
(define-fun let247 () Int (* let246 let87))
(define-fun let248 () Int fresh_pf24_div_r_bit9)
(define-fun let249 () Int (* let248 let91))
(define-fun let250 () Int fresh_pf23_div_r_bit8)
(define-fun let251 () Int (* let250 let95))
(define-fun let252 () Int fresh_pf22_div_r_bit7)
(define-fun let253 () Int (* let252 let99))
(define-fun let254 () Int fresh_pf21_div_r_bit6)
(define-fun let255 () Int (* let254 let103))
(define-fun let256 () Int fresh_pf20_div_r_bit5)
(define-fun let257 () Int (* let256 let107))
(define-fun let258 () Int fresh_pf19_div_r_bit4)
(define-fun let259 () Int (* let258 let111))
(define-fun let260 () Int fresh_pf18_div_r_bit3)
(define-fun let261 () Int (* let260 let115))
(define-fun let262 () Int fresh_pf17_div_r_bit2)
(define-fun let263 () Int (* let262 let119))
(define-fun let264 () Int fresh_pf16_div_r_bit1)
(define-fun let265 () Int (* let264 let123))
(define-fun let266 () Int fresh_pf15_div_r_bit0)
(define-fun let267 () Int (+ let266 let265 let263 let261 let259 let257 let255 let253 let251 let249 let247 let245 let243))
(define-fun let268 () Bool (= (mod (- let267 let132) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let269 () Int (* let242 let242))
(define-fun let270 () Bool (= (mod (- let269 let242) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let271 () Int (* let244 let244))
(define-fun let272 () Bool (= (mod (- let271 let244) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let273 () Int (* let246 let246))
(define-fun let274 () Bool (= (mod (- let273 let246) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let275 () Int (* let248 let248))
(define-fun let276 () Bool (= (mod (- let275 let248) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let277 () Int (* let250 let250))
(define-fun let278 () Bool (= (mod (- let277 let250) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let279 () Int (* let252 let252))
(define-fun let280 () Bool (= (mod (- let279 let252) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let281 () Int (* let254 let254))
(define-fun let282 () Bool (= (mod (- let281 let254) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let283 () Int (* let256 let256))
(define-fun let284 () Bool (= (mod (- let283 let256) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let285 () Int (* let258 let258))
(define-fun let286 () Bool (= (mod (- let285 let258) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let287 () Int (* let260 let260))
(define-fun let288 () Bool (= (mod (- let287 let260) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let289 () Int (* let262 let262))
(define-fun let290 () Bool (= (mod (- let289 let262) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let291 () Int (* let264 let264))
(define-fun let292 () Bool (= (mod (- let291 let264) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let293 () Int (* let266 let266))
(define-fun let294 () Bool (= (mod (- let293 let266) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let295 () Int (* let0 let79))
(define-fun let296 () Int (* let11 let83))
(define-fun let297 () Int (* let16 let87))
(define-fun let298 () Int (* let21 let91))
(define-fun let299 () Int (* let26 let95))
(define-fun let300 () Int (* let31 let99))
(define-fun let301 () Int (* let36 let103))
(define-fun let302 () Int (* let41 let107))
(define-fun let303 () Int (* let46 let111))
(define-fun let304 () Int (* let51 let115))
(define-fun let305 () Int (* let56 let119))
(define-fun let306 () Int (* let61 let123))
(define-fun let307 () Int (+ let66 let306 let305 let304 let303 let302 let301 let300 let299 let298 let297 let296 let295))
(define-fun let308 () Bool (= (mod (- let307 let191) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let309 () Int (* let0 let0))
(define-fun let310 () Bool (= (mod (- let309 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let311 () Int (* let11 let11))
(define-fun let312 () Bool (= (mod (- let311 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let313 () Int (* let16 let16))
(define-fun let314 () Bool (= (mod (- let313 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let315 () Int (* let21 let21))
(define-fun let316 () Bool (= (mod (- let315 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let317 () Int (* let26 let26))
(define-fun let318 () Bool (= (mod (- let317 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let319 () Int (* let31 let31))
(define-fun let320 () Bool (= (mod (- let319 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let321 () Int (* let36 let36))
(define-fun let322 () Bool (= (mod (- let321 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let323 () Int (* let41 let41))
(define-fun let324 () Bool (= (mod (- let323 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let325 () Int (* let46 let46))
(define-fun let326 () Bool (= (mod (- let325 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let327 () Int (* let51 let51))
(define-fun let328 () Bool (= (mod (- let327 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let329 () Int (* let56 let56))
(define-fun let330 () Bool (= (mod (- let329 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let331 () Int (* let61 let61))
(define-fun let332 () Bool (= (mod (- let331 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let333 () Int (* let66 let66))
(define-fun let334 () Bool (= (mod (- let333 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let335 () Bool (and let334 let332 let330 let328 let326 let324 let322 let320 let318 let316 let314 let312 let310 let308 let294 let292 let290 let288 let286 let284 let282 let280 let278 let276 let274 let272 let270 let268 let241 let197 let194 let189 let187 let185 let183 let181 let179 let177 let175 let173 let171 let169 let167 let165 let163 let161 let77))
(define-fun let336 () Bool (=> let335 let71))
(define-fun let337 () Bool (not let336))
(define-fun let66!p () (Poly Int) (PConst fresh_pf2_div_q_bit0))
(define-fun let333!p () (Poly Int) (PMul let66!p let66!p))
(define-fun let61!p () (Poly Int) (PConst fresh_pf3_div_q_bit1))
(define-fun let331!p () (Poly Int) (PMul let61!p let61!p))
(define-fun let56!p () (Poly Int) (PConst fresh_pf4_div_q_bit2))
(define-fun let329!p () (Poly Int) (PMul let56!p let56!p))
(define-fun let51!p () (Poly Int) (PConst fresh_pf5_div_q_bit3))
(define-fun let327!p () (Poly Int) (PMul let51!p let51!p))
(define-fun let46!p () (Poly Int) (PConst fresh_pf6_div_q_bit4))
(define-fun let325!p () (Poly Int) (PMul let46!p let46!p))
(define-fun let41!p () (Poly Int) (PConst fresh_pf7_div_q_bit5))
(define-fun let323!p () (Poly Int) (PMul let41!p let41!p))
(define-fun let36!p () (Poly Int) (PConst fresh_pf8_div_q_bit6))
(define-fun let321!p () (Poly Int) (PMul let36!p let36!p))
(define-fun let31!p () (Poly Int) (PConst fresh_pf9_div_q_bit7))
(define-fun let319!p () (Poly Int) (PMul let31!p let31!p))
(define-fun let26!p () (Poly Int) (PConst fresh_pf10_div_q_bit8))
(define-fun let317!p () (Poly Int) (PMul let26!p let26!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf11_div_q_bit9))
(define-fun let315!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf12_div_q_bit10))
(define-fun let313!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let11!p () (Poly Int) (PConst fresh_pf13_div_q_bit11))
(define-fun let311!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf14_div_q_bit12))
(define-fun let309!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let123!p () (Poly Int) (PConst 2))
(define-fun let306!p () (Poly Int) (PMul let61!p let123!p))
(define-fun let119!p () (Poly Int) (PConst 4))
(define-fun let305!p () (Poly Int) (PMul let56!p let119!p))
(define-fun let115!p () (Poly Int) (PConst 8))
(define-fun let304!p () (Poly Int) (PMul let51!p let115!p))
(define-fun let111!p () (Poly Int) (PConst 16))
(define-fun let303!p () (Poly Int) (PMul let46!p let111!p))
(define-fun let107!p () (Poly Int) (PConst 32))
(define-fun let302!p () (Poly Int) (PMul let41!p let107!p))
(define-fun let103!p () (Poly Int) (PConst 64))
(define-fun let301!p () (Poly Int) (PMul let36!p let103!p))
(define-fun let99!p () (Poly Int) (PConst 128))
(define-fun let300!p () (Poly Int) (PMul let31!p let99!p))
(define-fun let95!p () (Poly Int) (PConst 256))
(define-fun let299!p () (Poly Int) (PMul let26!p let95!p))
(define-fun let91!p () (Poly Int) (PConst 512))
(define-fun let298!p () (Poly Int) (PMul let21!p let91!p))
(define-fun let87!p () (Poly Int) (PConst 1024))
(define-fun let297!p () (Poly Int) (PMul let16!p let87!p))
(define-fun let83!p () (Poly Int) (PConst 2048))
(define-fun let296!p () (Poly Int) (PMul let11!p let83!p))
(define-fun let79!p () (Poly Int) (PConst 4096))
(define-fun let295!p () (Poly Int) (PMul let0!p let79!p))
(define-fun let307!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let66!p let306!p) let305!p) let304!p) let303!p) let302!p) let301!p) let300!p) let299!p) let298!p) let297!p) let296!p) let295!p))
(define-fun let191!p () (Poly Int) (PConst fresh_pf0_div_q))
(define-fun let266!p () (Poly Int) (PConst fresh_pf15_div_r_bit0))
(define-fun let293!p () (Poly Int) (PMul let266!p let266!p))
(define-fun let264!p () (Poly Int) (PConst fresh_pf16_div_r_bit1))
(define-fun let291!p () (Poly Int) (PMul let264!p let264!p))
(define-fun let262!p () (Poly Int) (PConst fresh_pf17_div_r_bit2))
(define-fun let289!p () (Poly Int) (PMul let262!p let262!p))
(define-fun let260!p () (Poly Int) (PConst fresh_pf18_div_r_bit3))
(define-fun let287!p () (Poly Int) (PMul let260!p let260!p))
(define-fun let258!p () (Poly Int) (PConst fresh_pf19_div_r_bit4))
(define-fun let285!p () (Poly Int) (PMul let258!p let258!p))
(define-fun let256!p () (Poly Int) (PConst fresh_pf20_div_r_bit5))
(define-fun let283!p () (Poly Int) (PMul let256!p let256!p))
(define-fun let254!p () (Poly Int) (PConst fresh_pf21_div_r_bit6))
(define-fun let281!p () (Poly Int) (PMul let254!p let254!p))
(define-fun let252!p () (Poly Int) (PConst fresh_pf22_div_r_bit7))
(define-fun let279!p () (Poly Int) (PMul let252!p let252!p))
(define-fun let250!p () (Poly Int) (PConst fresh_pf23_div_r_bit8))
(define-fun let277!p () (Poly Int) (PMul let250!p let250!p))
(define-fun let248!p () (Poly Int) (PConst fresh_pf24_div_r_bit9))
(define-fun let275!p () (Poly Int) (PMul let248!p let248!p))
(define-fun let246!p () (Poly Int) (PConst fresh_pf25_div_r_bit10))
(define-fun let273!p () (Poly Int) (PMul let246!p let246!p))
(define-fun let244!p () (Poly Int) (PConst fresh_pf26_div_r_bit11))
(define-fun let271!p () (Poly Int) (PMul let244!p let244!p))
(define-fun let242!p () (Poly Int) (PConst fresh_pf27_div_r_bit12))
(define-fun let269!p () (Poly Int) (PMul let242!p let242!p))
(define-fun let265!p () (Poly Int) (PMul let264!p let123!p))
(define-fun let263!p () (Poly Int) (PMul let262!p let119!p))
(define-fun let261!p () (Poly Int) (PMul let260!p let115!p))
(define-fun let259!p () (Poly Int) (PMul let258!p let111!p))
(define-fun let257!p () (Poly Int) (PMul let256!p let107!p))
(define-fun let255!p () (Poly Int) (PMul let254!p let103!p))
(define-fun let253!p () (Poly Int) (PMul let252!p let99!p))
(define-fun let251!p () (Poly Int) (PMul let250!p let95!p))
(define-fun let249!p () (Poly Int) (PMul let248!p let91!p))
(define-fun let247!p () (Poly Int) (PMul let246!p let87!p))
(define-fun let245!p () (Poly Int) (PMul let244!p let83!p))
(define-fun let243!p () (Poly Int) (PMul let242!p let79!p))
(define-fun let267!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let266!p let265!p) let263!p) let261!p) let259!p) let257!p) let255!p) let253!p) let251!p) let249!p) let247!p) let245!p) let243!p))
(define-fun let132!p () (Poly Int) (PConst fresh_pf1_div_r))
(define-fun let2!p () (Poly Int) (PConst 1))
(define-fun let1!p () (Poly Int) (PConst 0))
(define-fun let129!p () (Poly Int) (PAdd (PMul (PConst sel_1) let2!p) (PMul (PSub (PConst 1) (PConst sel_1)) let1!p)))
(define-fun let126!p () (Poly Int) (PAdd (PMul (PConst sel_2) let123!p) (PMul (PSub (PConst 1) (PConst sel_2)) let1!p)))
(define-fun let122!p () (Poly Int) (PAdd (PMul (PConst sel_3) let119!p) (PMul (PSub (PConst 1) (PConst sel_3)) let1!p)))
(define-fun let118!p () (Poly Int) (PAdd (PMul (PConst sel_4) let115!p) (PMul (PSub (PConst 1) (PConst sel_4)) let1!p)))
(define-fun let114!p () (Poly Int) (PAdd (PMul (PConst sel_5) let111!p) (PMul (PSub (PConst 1) (PConst sel_5)) let1!p)))
(define-fun let110!p () (Poly Int) (PAdd (PMul (PConst sel_6) let107!p) (PMul (PSub (PConst 1) (PConst sel_6)) let1!p)))
(define-fun let106!p () (Poly Int) (PAdd (PMul (PConst sel_7) let103!p) (PMul (PSub (PConst 1) (PConst sel_7)) let1!p)))
(define-fun let102!p () (Poly Int) (PAdd (PMul (PConst sel_8) let99!p) (PMul (PSub (PConst 1) (PConst sel_8)) let1!p)))
(define-fun let98!p () (Poly Int) (PAdd (PMul (PConst sel_9) let95!p) (PMul (PSub (PConst 1) (PConst sel_9)) let1!p)))
(define-fun let94!p () (Poly Int) (PAdd (PMul (PConst sel_10) let91!p) (PMul (PSub (PConst 1) (PConst sel_10)) let1!p)))
(define-fun let90!p () (Poly Int) (PAdd (PMul (PConst sel_11) let87!p) (PMul (PSub (PConst 1) (PConst sel_11)) let1!p)))
(define-fun let86!p () (Poly Int) (PAdd (PMul (PConst sel_12) let83!p) (PMul (PSub (PConst 1) (PConst sel_12)) let1!p)))
(define-fun let82!p () (Poly Int) (PAdd (PMul (PConst sel_13) let79!p) (PMul (PSub (PConst 1) (PConst sel_13)) let1!p)))
(define-fun let130!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let129!p let126!p) let122!p) let118!p) let114!p) let110!p) let106!p) let102!p) let98!p) let94!p) let90!p) let86!p) let82!p))
(define-fun let240!p () (Poly Int) (PMul let191!p let130!p))
(define-fun let237!p () (Poly Int) (PAdd (PMul (PConst sel_14) let2!p) (PMul (PSub (PConst 1) (PConst sel_14)) let1!p)))
(define-fun let234!p () (Poly Int) (PAdd (PMul (PConst sel_15) let123!p) (PMul (PSub (PConst 1) (PConst sel_15)) let1!p)))
(define-fun let231!p () (Poly Int) (PAdd (PMul (PConst sel_16) let119!p) (PMul (PSub (PConst 1) (PConst sel_16)) let1!p)))
(define-fun let228!p () (Poly Int) (PAdd (PMul (PConst sel_17) let115!p) (PMul (PSub (PConst 1) (PConst sel_17)) let1!p)))
(define-fun let225!p () (Poly Int) (PAdd (PMul (PConst sel_18) let111!p) (PMul (PSub (PConst 1) (PConst sel_18)) let1!p)))
(define-fun let222!p () (Poly Int) (PAdd (PMul (PConst sel_19) let107!p) (PMul (PSub (PConst 1) (PConst sel_19)) let1!p)))
(define-fun let219!p () (Poly Int) (PAdd (PMul (PConst sel_20) let103!p) (PMul (PSub (PConst 1) (PConst sel_20)) let1!p)))
(define-fun let216!p () (Poly Int) (PAdd (PMul (PConst sel_21) let99!p) (PMul (PSub (PConst 1) (PConst sel_21)) let1!p)))
(define-fun let213!p () (Poly Int) (PAdd (PMul (PConst sel_22) let95!p) (PMul (PSub (PConst 1) (PConst sel_22)) let1!p)))
(define-fun let210!p () (Poly Int) (PAdd (PMul (PConst sel_23) let91!p) (PMul (PSub (PConst 1) (PConst sel_23)) let1!p)))
(define-fun let207!p () (Poly Int) (PAdd (PMul (PConst sel_24) let87!p) (PMul (PSub (PConst 1) (PConst sel_24)) let1!p)))
(define-fun let204!p () (Poly Int) (PAdd (PMul (PConst sel_25) let83!p) (PMul (PSub (PConst 1) (PConst sel_25)) let1!p)))
(define-fun let201!p () (Poly Int) (PAdd (PMul (PConst sel_26) let79!p) (PMul (PSub (PConst 1) (PConst sel_26)) let1!p)))
(define-fun let238!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let237!p let234!p) let231!p) let228!p) let225!p) let222!p) let219!p) let216!p) let213!p) let210!p) let207!p) let204!p) let201!p))
(define-fun let198!p () (Poly Int) (PNeg let132!p))
(define-fun let239!p () (Poly Int) (PAdd let238!p let198!p))
(define-fun let195!p () (Poly Int) (PConst fresh_pf28_is_zero_inv))
(define-fun let190!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581176322))
(define-fun let192!p () (Poly Int) (PAdd let191!p let190!p))
(define-fun let196!p () (Poly Int) (PMul let195!p let192!p))
(define-fun let73!p () (Poly Int) (PConst fresh_pf29_is_zero))
(define-fun let74!p () (Poly Int) (PNeg let73!p))
(define-fun let75!p () (Poly Int) (PAdd let74!p let2!p))
(define-fun let193!p () (Poly Int) (PMul let73!p let192!p))
(define-fun let159!p () (Poly Int) (PConst fresh_pf30_cmp_bit0))
(define-fun let188!p () (Poly Int) (PMul let159!p let159!p))
(define-fun let157!p () (Poly Int) (PConst fresh_pf31_cmp_bit1))
(define-fun let186!p () (Poly Int) (PMul let157!p let157!p))
(define-fun let155!p () (Poly Int) (PConst fresh_pf32_cmp_bit2))
(define-fun let184!p () (Poly Int) (PMul let155!p let155!p))
(define-fun let153!p () (Poly Int) (PConst fresh_pf33_cmp_bit3))
(define-fun let182!p () (Poly Int) (PMul let153!p let153!p))
(define-fun let151!p () (Poly Int) (PConst fresh_pf34_cmp_bit4))
(define-fun let180!p () (Poly Int) (PMul let151!p let151!p))
(define-fun let149!p () (Poly Int) (PConst fresh_pf35_cmp_bit5))
(define-fun let178!p () (Poly Int) (PMul let149!p let149!p))
(define-fun let147!p () (Poly Int) (PConst fresh_pf36_cmp_bit6))
(define-fun let176!p () (Poly Int) (PMul let147!p let147!p))
(define-fun let145!p () (Poly Int) (PConst fresh_pf37_cmp_bit7))
(define-fun let174!p () (Poly Int) (PMul let145!p let145!p))
(define-fun let143!p () (Poly Int) (PConst fresh_pf38_cmp_bit8))
(define-fun let172!p () (Poly Int) (PMul let143!p let143!p))
(define-fun let141!p () (Poly Int) (PConst fresh_pf39_cmp_bit9))
(define-fun let170!p () (Poly Int) (PMul let141!p let141!p))
(define-fun let139!p () (Poly Int) (PConst fresh_pf40_cmp_bit10))
(define-fun let168!p () (Poly Int) (PMul let139!p let139!p))
(define-fun let137!p () (Poly Int) (PConst fresh_pf41_cmp_bit11))
(define-fun let166!p () (Poly Int) (PMul let137!p let137!p))
(define-fun let135!p () (Poly Int) (PConst fresh_pf42_cmp_bit12))
(define-fun let164!p () (Poly Int) (PMul let135!p let135!p))
(define-fun let72!p () (Poly Int) (PConst fresh_pf43_cmp_bit13))
(define-fun let162!p () (Poly Int) (PMul let72!p let72!p))
(define-fun let158!p () (Poly Int) (PMul let157!p let123!p))
(define-fun let156!p () (Poly Int) (PMul let155!p let119!p))
(define-fun let154!p () (Poly Int) (PMul let153!p let115!p))
(define-fun let152!p () (Poly Int) (PMul let151!p let111!p))
(define-fun let150!p () (Poly Int) (PMul let149!p let107!p))
(define-fun let148!p () (Poly Int) (PMul let147!p let103!p))
(define-fun let146!p () (Poly Int) (PMul let145!p let99!p))
(define-fun let144!p () (Poly Int) (PMul let143!p let95!p))
(define-fun let142!p () (Poly Int) (PMul let141!p let91!p))
(define-fun let140!p () (Poly Int) (PMul let139!p let87!p))
(define-fun let138!p () (Poly Int) (PMul let137!p let83!p))
(define-fun let136!p () (Poly Int) (PMul let135!p let79!p))
(define-fun let78!p () (Poly Int) (PConst 8192))
(define-fun let134!p () (Poly Int) (PMul let72!p let78!p))
(define-fun let160!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let159!p let158!p) let156!p) let154!p) let152!p) let150!p) let148!p) let146!p) let144!p) let142!p) let140!p) let138!p) let136!p) let134!p))
(define-fun let131!p () (Poly Int) (PNeg let130!p))
(define-fun let133!p () (Poly Int) (PAdd (PAdd let132!p let131!p) let78!p))
(define-fun let76!p () (Poly Int) (PMul let75!p let72!p))
; native part
(assert (>= fresh_pf14_div_q_bit12 0)) ; native 0
(assert (< fresh_pf14_div_q_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf13_div_q_bit11 0)) ; native 2
(assert (< fresh_pf13_div_q_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf12_div_q_bit10 0)) ; native 4
(assert (< fresh_pf12_div_q_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf11_div_q_bit9 0)) ; native 6
(assert (< fresh_pf11_div_q_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf10_div_q_bit8 0)) ; native 8
(assert (< fresh_pf10_div_q_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf9_div_q_bit7 0)) ; native 10
(assert (< fresh_pf9_div_q_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf8_div_q_bit6 0)) ; native 12
(assert (< fresh_pf8_div_q_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf7_div_q_bit5 0)) ; native 14
(assert (< fresh_pf7_div_q_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf6_div_q_bit4 0)) ; native 16
(assert (< fresh_pf6_div_q_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf5_div_q_bit3 0)) ; native 18
(assert (< fresh_pf5_div_q_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf4_div_q_bit2 0)) ; native 20
(assert (< fresh_pf4_div_q_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf3_div_q_bit1 0)) ; native 22
(assert (< fresh_pf3_div_q_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf2_div_q_bit0 0)) ; native 24
(assert (< fresh_pf2_div_q_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf43_cmp_bit13 0)) ; native 26
(assert (< fresh_pf43_cmp_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf29_is_zero 0)) ; native 28
(assert (< fresh_pf29_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf1_div_r 0)) ; native 30
(assert (< fresh_pf1_div_r 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf42_cmp_bit12 0)) ; native 32
(assert (< fresh_pf42_cmp_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf41_cmp_bit11 0)) ; native 34
(assert (< fresh_pf41_cmp_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf40_cmp_bit10 0)) ; native 36
(assert (< fresh_pf40_cmp_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf39_cmp_bit9 0)) ; native 38
(assert (< fresh_pf39_cmp_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= fresh_pf38_cmp_bit8 0)) ; native 40
(assert (< fresh_pf38_cmp_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= fresh_pf37_cmp_bit7 0)) ; native 42
(assert (< fresh_pf37_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= fresh_pf36_cmp_bit6 0)) ; native 44
(assert (< fresh_pf36_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= fresh_pf35_cmp_bit5 0)) ; native 46
(assert (< fresh_pf35_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= fresh_pf34_cmp_bit4 0)) ; native 48
(assert (< fresh_pf34_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= fresh_pf33_cmp_bit3 0)) ; native 50
(assert (< fresh_pf33_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= fresh_pf32_cmp_bit2 0)) ; native 52
(assert (< fresh_pf32_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= fresh_pf31_cmp_bit1 0)) ; native 54
(assert (< fresh_pf31_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= fresh_pf30_cmp_bit0 0)) ; native 56
(assert (< fresh_pf30_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= fresh_pf0_div_q 0)) ; native 58
(assert (< fresh_pf0_div_q 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= fresh_pf28_is_zero_inv 0)) ; native 60
(assert (< fresh_pf28_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= fresh_pf27_div_r_bit12 0)) ; native 62
(assert (< fresh_pf27_div_r_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= fresh_pf26_div_r_bit11 0)) ; native 64
(assert (< fresh_pf26_div_r_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= fresh_pf25_div_r_bit10 0)) ; native 66
(assert (< fresh_pf25_div_r_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= fresh_pf24_div_r_bit9 0)) ; native 68
(assert (< fresh_pf24_div_r_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= fresh_pf23_div_r_bit8 0)) ; native 70
(assert (< fresh_pf23_div_r_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= fresh_pf22_div_r_bit7 0)) ; native 72
(assert (< fresh_pf22_div_r_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= fresh_pf21_div_r_bit6 0)) ; native 74
(assert (< fresh_pf21_div_r_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert (>= fresh_pf20_div_r_bit5 0)) ; native 76
(assert (< fresh_pf20_div_r_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 77
(assert (>= fresh_pf19_div_r_bit4 0)) ; native 78
(assert (< fresh_pf19_div_r_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 79
(assert (>= fresh_pf18_div_r_bit3 0)) ; native 80
(assert (< fresh_pf18_div_r_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 81
(assert (>= fresh_pf17_div_r_bit2 0)) ; native 82
(assert (< fresh_pf17_div_r_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 83
(assert (>= fresh_pf16_div_r_bit1 0)) ; native 84
(assert (< fresh_pf16_div_r_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 85
(assert (>= fresh_pf15_div_r_bit0 0)) ; native 86
(assert (< fresh_pf15_div_r_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 87
(assert let334) ; native 88
(assert let332) ; native 89
(assert let330) ; native 90
(assert let328) ; native 91
(assert let326) ; native 92
(assert let324) ; native 93
(assert let322) ; native 94
(assert let320) ; native 95
(assert let318) ; native 96
(assert let316) ; native 97
(assert let314) ; native 98
(assert let312) ; native 99
(assert let310) ; native 100
(assert let308) ; native 101
(assert let294) ; native 102
(assert let292) ; native 103
(assert let290) ; native 104
(assert let288) ; native 105
(assert let286) ; native 106
(assert let284) ; native 107
(assert let282) ; native 108
(assert let280) ; native 109
(assert let278) ; native 110
(assert let276) ; native 111
(assert let274) ; native 112
(assert let272) ; native 113
(assert let270) ; native 114
(assert let268) ; native 115
(assert let241) ; native 116
(assert let197) ; native 117
(assert let194) ; native 118
(assert let189) ; native 119
(assert let187) ; native 120
(assert let185) ; native 121
(assert let183) ; native 122
(assert let181) ; native 123
(assert let179) ; native 124
(assert let177) ; native 125
(assert let175) ; native 126
(assert let173) ; native 127
(assert let171) ; native 128
(assert let169) ; native 129
(assert let167) ; native 130
(assert let165) ; native 131
(assert let163) ; native 132
(assert let161) ; native 133
(assert let77) ; native 134
(assert (not let71)) ; native 135
; selector definitions
(assert (= sel_1 (ite let128 1 0))) ; def sel_1
(assert (= sel_2 (ite let125 1 0))) ; def sel_2
(assert (= sel_3 (ite let121 1 0))) ; def sel_3
(assert (= sel_4 (ite let117 1 0))) ; def sel_4
(assert (= sel_5 (ite let113 1 0))) ; def sel_5
(assert (= sel_6 (ite let109 1 0))) ; def sel_6
(assert (= sel_7 (ite let105 1 0))) ; def sel_7
(assert (= sel_8 (ite let101 1 0))) ; def sel_8
(assert (= sel_9 (ite let97 1 0))) ; def sel_9
(assert (= sel_10 (ite let93 1 0))) ; def sel_10
(assert (= sel_11 (ite let89 1 0))) ; def sel_11
(assert (= sel_12 (ite let85 1 0))) ; def sel_12
(assert (= sel_13 (ite let81 1 0))) ; def sel_13
(assert (= sel_14 (ite let236 1 0))) ; def sel_14
(assert (= sel_15 (ite let233 1 0))) ; def sel_15
(assert (= sel_16 (ite let230 1 0))) ; def sel_16
(assert (= sel_17 (ite let227 1 0))) ; def sel_17
(assert (= sel_18 (ite let224 1 0))) ; def sel_18
(assert (= sel_19 (ite let221 1 0))) ; def sel_19
(assert (= sel_20 (ite let218 1 0))) ; def sel_20
(assert (= sel_21 (ite let215 1 0))) ; def sel_21
(assert (= sel_22 (ite let212 1 0))) ; def sel_22
(assert (= sel_23 (ite let209 1 0))) ; def sel_23
(assert (= sel_24 (ite let206 1 0))) ; def sel_24
(assert (= sel_25 (ite let203 1 0))) ; def sel_25
(assert (= sel_26 (ite let200 1 0))) ; def sel_26
; algebraic part
(assert (eqmodP1 let333!p let66!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 88
(assert (eqmodP1 let331!p let61!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 89
(assert (eqmodP1 let329!p let56!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 90
(assert (eqmodP1 let327!p let51!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 91
(assert (eqmodP1 let325!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 92
(assert (eqmodP1 let323!p let41!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 93
(assert (eqmodP1 let321!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 94
(assert (eqmodP1 let319!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 95
(assert (eqmodP1 let317!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 96
(assert (eqmodP1 let315!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 97
(assert (eqmodP1 let313!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 98
(assert (eqmodP1 let311!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 99
(assert (eqmodP1 let309!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 100
(assert (eqmodP1 let307!p let191!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 101
(assert (eqmodP1 let293!p let266!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 102
(assert (eqmodP1 let291!p let264!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 103
(assert (eqmodP1 let289!p let262!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 104
(assert (eqmodP1 let287!p let260!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 105
(assert (eqmodP1 let285!p let258!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 106
(assert (eqmodP1 let283!p let256!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 107
(assert (eqmodP1 let281!p let254!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 108
(assert (eqmodP1 let279!p let252!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 109
(assert (eqmodP1 let277!p let250!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 110
(assert (eqmodP1 let275!p let248!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 111
(assert (eqmodP1 let273!p let246!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 112
(assert (eqmodP1 let271!p let244!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 113
(assert (eqmodP1 let269!p let242!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 114
(assert (eqmodP1 let267!p let132!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 115
(assert (eqmodP1 let240!p let239!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 116
(assert (eqmodP1 let196!p let75!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 117
(assert (eqmodP1 let193!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 118
(assert (eqmodP1 let188!p let159!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 119
(assert (eqmodP1 let186!p let157!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 120
(assert (eqmodP1 let184!p let155!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 121
(assert (eqmodP1 let182!p let153!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 122
(assert (eqmodP1 let180!p let151!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 123
(assert (eqmodP1 let178!p let149!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 124
(assert (eqmodP1 let176!p let147!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 125
(assert (eqmodP1 let174!p let145!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 126
(assert (eqmodP1 let172!p let143!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 127
(assert (eqmodP1 let170!p let141!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 128
(assert (eqmodP1 let168!p let139!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 129
(assert (eqmodP1 let166!p let137!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 130
(assert (eqmodP1 let164!p let135!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 131
(assert (eqmodP1 let162!p let72!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 132
(assert (eqmodP1 let160!p let133!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 133
(assert (eqmodP1 let76!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 134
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
(check-sat)
(exit)
