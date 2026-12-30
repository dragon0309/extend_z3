; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvurem_11.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 41/41/41/41 disj 0/0/0/0 neg 1/0/1/0 other 76/0/76/0; selectors 22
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
(declare-fun fresh_pf23_div_r_bit10 () Int)
(declare-fun b () (_ BitVec 11))
(declare-fun a () (_ BitVec 11))
(declare-fun fresh_pf22_div_r_bit9 () Int)
(declare-fun fresh_pf21_div_r_bit8 () Int)
(declare-fun fresh_pf20_div_r_bit7 () Int)
(declare-fun fresh_pf19_div_r_bit6 () Int)
(declare-fun fresh_pf18_div_r_bit5 () Int)
(declare-fun fresh_pf17_div_r_bit4 () Int)
(declare-fun fresh_pf16_div_r_bit3 () Int)
(declare-fun fresh_pf15_div_r_bit2 () Int)
(declare-fun fresh_pf14_div_r_bit1 () Int)
(declare-fun fresh_pf13_div_r_bit0 () Int)
(declare-fun fresh_pf37_cmp_bit11 () Int)
(declare-fun fresh_pf25_is_zero () Int)
(declare-fun fresh_pf1_div_r () Int)
(declare-fun fresh_pf36_cmp_bit10 () Int)
(declare-fun fresh_pf35_cmp_bit9 () Int)
(declare-fun fresh_pf34_cmp_bit8 () Int)
(declare-fun fresh_pf33_cmp_bit7 () Int)
(declare-fun fresh_pf32_cmp_bit6 () Int)
(declare-fun fresh_pf31_cmp_bit5 () Int)
(declare-fun fresh_pf30_cmp_bit4 () Int)
(declare-fun fresh_pf29_cmp_bit3 () Int)
(declare-fun fresh_pf28_cmp_bit2 () Int)
(declare-fun fresh_pf27_cmp_bit1 () Int)
(declare-fun fresh_pf26_cmp_bit0 () Int)
(declare-fun fresh_pf0_div_q () Int)
(declare-fun fresh_pf24_is_zero_inv () Int)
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
(define-fun let0 () Int fresh_pf23_div_r_bit10)
(define-fun let1 () Int 0)
(define-fun let2 () Int 1)
(define-fun let3 () (_ BitVec 1) #b1)
(define-fun let4 () (_ BitVec 11) b)
(define-fun let5 () (_ BitVec 11) a)
(define-fun let6 () (_ BitVec 11) (bvurem let5 let4))
(define-fun let7 () (_ BitVec 1) ((_ extract 10 10) let6))
(define-fun let8 () Bool (= let7 let3))
(define-fun let9 () Int (ite let8 let2 let1))
(define-fun let10 () Bool (= (mod (- let9 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let11 () Int fresh_pf22_div_r_bit9)
(define-fun let12 () (_ BitVec 1) ((_ extract 9 9) let6))
(define-fun let13 () Bool (= let12 let3))
(define-fun let14 () Int (ite let13 let2 let1))
(define-fun let15 () Bool (= (mod (- let14 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Int fresh_pf21_div_r_bit8)
(define-fun let17 () (_ BitVec 1) ((_ extract 8 8) let6))
(define-fun let18 () Bool (= let17 let3))
(define-fun let19 () Int (ite let18 let2 let1))
(define-fun let20 () Bool (= (mod (- let19 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int fresh_pf20_div_r_bit7)
(define-fun let22 () (_ BitVec 1) ((_ extract 7 7) let6))
(define-fun let23 () Bool (= let22 let3))
(define-fun let24 () Int (ite let23 let2 let1))
(define-fun let25 () Bool (= (mod (- let24 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Int fresh_pf19_div_r_bit6)
(define-fun let27 () (_ BitVec 1) ((_ extract 6 6) let6))
(define-fun let28 () Bool (= let27 let3))
(define-fun let29 () Int (ite let28 let2 let1))
(define-fun let30 () Bool (= (mod (- let29 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Int fresh_pf18_div_r_bit5)
(define-fun let32 () (_ BitVec 1) ((_ extract 5 5) let6))
(define-fun let33 () Bool (= let32 let3))
(define-fun let34 () Int (ite let33 let2 let1))
(define-fun let35 () Bool (= (mod (- let34 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let36 () Int fresh_pf17_div_r_bit4)
(define-fun let37 () (_ BitVec 1) ((_ extract 4 4) let6))
(define-fun let38 () Bool (= let37 let3))
(define-fun let39 () Int (ite let38 let2 let1))
(define-fun let40 () Bool (= (mod (- let39 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Int fresh_pf16_div_r_bit3)
(define-fun let42 () (_ BitVec 1) ((_ extract 3 3) let6))
(define-fun let43 () Bool (= let42 let3))
(define-fun let44 () Int (ite let43 let2 let1))
(define-fun let45 () Bool (= (mod (- let44 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Int fresh_pf15_div_r_bit2)
(define-fun let47 () (_ BitVec 1) ((_ extract 2 2) let6))
(define-fun let48 () Bool (= let47 let3))
(define-fun let49 () Int (ite let48 let2 let1))
(define-fun let50 () Bool (= (mod (- let49 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let51 () Int fresh_pf14_div_r_bit1)
(define-fun let52 () (_ BitVec 1) ((_ extract 1 1) let6))
(define-fun let53 () Bool (= let52 let3))
(define-fun let54 () Int (ite let53 let2 let1))
(define-fun let55 () Bool (= (mod (- let54 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let56 () Int fresh_pf13_div_r_bit0)
(define-fun let57 () (_ BitVec 1) ((_ extract 0 0) let6))
(define-fun let58 () Bool (= let57 let3))
(define-fun let59 () Int (ite let58 let2 let1))
(define-fun let60 () Bool (= (mod (- let59 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let61 () Bool (and let60 let55 let50 let45 let40 let35 let30 let25 let20 let15 let10))
(define-fun let62 () Int fresh_pf37_cmp_bit11)
(define-fun let63 () Int fresh_pf25_is_zero)
(define-fun let64 () Int (- let63))
(define-fun let65 () Int (+ let64 let2))
(define-fun let66 () Int (* let65 let62))
(define-fun let67 () Bool (= (mod (- let66 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let68 () Int 2048)
(define-fun let69 () Int 1024)
(define-fun let70 () (_ BitVec 1) ((_ extract 10 10) let4))
(define-fun let71 () Bool (= let70 let3))
(define-fun let72 () Int (ite let71 let69 let1))
(define-fun let73 () Int 512)
(define-fun let74 () (_ BitVec 1) ((_ extract 9 9) let4))
(define-fun let75 () Bool (= let74 let3))
(define-fun let76 () Int (ite let75 let73 let1))
(define-fun let77 () Int 256)
(define-fun let78 () (_ BitVec 1) ((_ extract 8 8) let4))
(define-fun let79 () Bool (= let78 let3))
(define-fun let80 () Int (ite let79 let77 let1))
(define-fun let81 () Int 128)
(define-fun let82 () (_ BitVec 1) ((_ extract 7 7) let4))
(define-fun let83 () Bool (= let82 let3))
(define-fun let84 () Int (ite let83 let81 let1))
(define-fun let85 () Int 64)
(define-fun let86 () (_ BitVec 1) ((_ extract 6 6) let4))
(define-fun let87 () Bool (= let86 let3))
(define-fun let88 () Int (ite let87 let85 let1))
(define-fun let89 () Int 32)
(define-fun let90 () (_ BitVec 1) ((_ extract 5 5) let4))
(define-fun let91 () Bool (= let90 let3))
(define-fun let92 () Int (ite let91 let89 let1))
(define-fun let93 () Int 16)
(define-fun let94 () (_ BitVec 1) ((_ extract 4 4) let4))
(define-fun let95 () Bool (= let94 let3))
(define-fun let96 () Int (ite let95 let93 let1))
(define-fun let97 () Int 8)
(define-fun let98 () (_ BitVec 1) ((_ extract 3 3) let4))
(define-fun let99 () Bool (= let98 let3))
(define-fun let100 () Int (ite let99 let97 let1))
(define-fun let101 () Int 4)
(define-fun let102 () (_ BitVec 1) ((_ extract 2 2) let4))
(define-fun let103 () Bool (= let102 let3))
(define-fun let104 () Int (ite let103 let101 let1))
(define-fun let105 () Int 2)
(define-fun let106 () (_ BitVec 1) ((_ extract 1 1) let4))
(define-fun let107 () Bool (= let106 let3))
(define-fun let108 () Int (ite let107 let105 let1))
(define-fun let109 () (_ BitVec 1) ((_ extract 0 0) let4))
(define-fun let110 () Bool (= let109 let3))
(define-fun let111 () Int (ite let110 let2 let1))
(define-fun let112 () Int (+ let111 let108 let104 let100 let96 let92 let88 let84 let80 let76 let72))
(define-fun let113 () Int (- let112))
(define-fun let114 () Int fresh_pf1_div_r)
(define-fun let115 () Int (+ let114 let113 let68))
(define-fun let116 () Int (* let62 let68))
(define-fun let117 () Int fresh_pf36_cmp_bit10)
(define-fun let118 () Int (* let117 let69))
(define-fun let119 () Int fresh_pf35_cmp_bit9)
(define-fun let120 () Int (* let119 let73))
(define-fun let121 () Int fresh_pf34_cmp_bit8)
(define-fun let122 () Int (* let121 let77))
(define-fun let123 () Int fresh_pf33_cmp_bit7)
(define-fun let124 () Int (* let123 let81))
(define-fun let125 () Int fresh_pf32_cmp_bit6)
(define-fun let126 () Int (* let125 let85))
(define-fun let127 () Int fresh_pf31_cmp_bit5)
(define-fun let128 () Int (* let127 let89))
(define-fun let129 () Int fresh_pf30_cmp_bit4)
(define-fun let130 () Int (* let129 let93))
(define-fun let131 () Int fresh_pf29_cmp_bit3)
(define-fun let132 () Int (* let131 let97))
(define-fun let133 () Int fresh_pf28_cmp_bit2)
(define-fun let134 () Int (* let133 let101))
(define-fun let135 () Int fresh_pf27_cmp_bit1)
(define-fun let136 () Int (* let135 let105))
(define-fun let137 () Int fresh_pf26_cmp_bit0)
(define-fun let138 () Int (+ let137 let136 let134 let132 let130 let128 let126 let124 let122 let120 let118 let116))
(define-fun let139 () Bool (= (mod (- let138 let115) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let140 () Int (* let62 let62))
(define-fun let141 () Bool (= (mod (- let140 let62) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let142 () Int (* let117 let117))
(define-fun let143 () Bool (= (mod (- let142 let117) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let144 () Int (* let119 let119))
(define-fun let145 () Bool (= (mod (- let144 let119) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let146 () Int (* let121 let121))
(define-fun let147 () Bool (= (mod (- let146 let121) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let148 () Int (* let123 let123))
(define-fun let149 () Bool (= (mod (- let148 let123) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let150 () Int (* let125 let125))
(define-fun let151 () Bool (= (mod (- let150 let125) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let152 () Int (* let127 let127))
(define-fun let153 () Bool (= (mod (- let152 let127) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let154 () Int (* let129 let129))
(define-fun let155 () Bool (= (mod (- let154 let129) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let156 () Int (* let131 let131))
(define-fun let157 () Bool (= (mod (- let156 let131) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let158 () Int (* let133 let133))
(define-fun let159 () Bool (= (mod (- let158 let133) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let160 () Int (* let135 let135))
(define-fun let161 () Bool (= (mod (- let160 let135) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let162 () Int (* let137 let137))
(define-fun let163 () Bool (= (mod (- let162 let137) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let164 () Int 52435875175126190479447740508185965837690552500527637822603658699938581182466)
(define-fun let165 () Int fresh_pf0_div_q)
(define-fun let166 () Int (+ let165 let164))
(define-fun let167 () Int (* let63 let166))
(define-fun let168 () Bool (= (mod (- let167 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let169 () Int fresh_pf24_is_zero_inv)
(define-fun let170 () Int (* let169 let166))
(define-fun let171 () Bool (= (mod (- let170 let65) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let172 () Int (- let114))
(define-fun let173 () (_ BitVec 1) ((_ extract 10 10) let5))
(define-fun let174 () Bool (= let173 let3))
(define-fun let175 () Int (ite let174 let69 let1))
(define-fun let176 () (_ BitVec 1) ((_ extract 9 9) let5))
(define-fun let177 () Bool (= let176 let3))
(define-fun let178 () Int (ite let177 let73 let1))
(define-fun let179 () (_ BitVec 1) ((_ extract 8 8) let5))
(define-fun let180 () Bool (= let179 let3))
(define-fun let181 () Int (ite let180 let77 let1))
(define-fun let182 () (_ BitVec 1) ((_ extract 7 7) let5))
(define-fun let183 () Bool (= let182 let3))
(define-fun let184 () Int (ite let183 let81 let1))
(define-fun let185 () (_ BitVec 1) ((_ extract 6 6) let5))
(define-fun let186 () Bool (= let185 let3))
(define-fun let187 () Int (ite let186 let85 let1))
(define-fun let188 () (_ BitVec 1) ((_ extract 5 5) let5))
(define-fun let189 () Bool (= let188 let3))
(define-fun let190 () Int (ite let189 let89 let1))
(define-fun let191 () (_ BitVec 1) ((_ extract 4 4) let5))
(define-fun let192 () Bool (= let191 let3))
(define-fun let193 () Int (ite let192 let93 let1))
(define-fun let194 () (_ BitVec 1) ((_ extract 3 3) let5))
(define-fun let195 () Bool (= let194 let3))
(define-fun let196 () Int (ite let195 let97 let1))
(define-fun let197 () (_ BitVec 1) ((_ extract 2 2) let5))
(define-fun let198 () Bool (= let197 let3))
(define-fun let199 () Int (ite let198 let101 let1))
(define-fun let200 () (_ BitVec 1) ((_ extract 1 1) let5))
(define-fun let201 () Bool (= let200 let3))
(define-fun let202 () Int (ite let201 let105 let1))
(define-fun let203 () (_ BitVec 1) ((_ extract 0 0) let5))
(define-fun let204 () Bool (= let203 let3))
(define-fun let205 () Int (ite let204 let2 let1))
(define-fun let206 () Int (+ let205 let202 let199 let196 let193 let190 let187 let184 let181 let178 let175))
(define-fun let207 () Int (+ let206 let172))
(define-fun let208 () Int (* let165 let112))
(define-fun let209 () Bool (= (mod (- let208 let207) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let210 () Int (* let0 let69))
(define-fun let211 () Int (* let11 let73))
(define-fun let212 () Int (* let16 let77))
(define-fun let213 () Int (* let21 let81))
(define-fun let214 () Int (* let26 let85))
(define-fun let215 () Int (* let31 let89))
(define-fun let216 () Int (* let36 let93))
(define-fun let217 () Int (* let41 let97))
(define-fun let218 () Int (* let46 let101))
(define-fun let219 () Int (* let51 let105))
(define-fun let220 () Int (+ let56 let219 let218 let217 let216 let215 let214 let213 let212 let211 let210))
(define-fun let221 () Bool (= (mod (- let220 let114) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let222 () Int (* let0 let0))
(define-fun let223 () Bool (= (mod (- let222 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let224 () Int (* let11 let11))
(define-fun let225 () Bool (= (mod (- let224 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let226 () Int (* let16 let16))
(define-fun let227 () Bool (= (mod (- let226 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let228 () Int (* let21 let21))
(define-fun let229 () Bool (= (mod (- let228 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let230 () Int (* let26 let26))
(define-fun let231 () Bool (= (mod (- let230 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let232 () Int (* let31 let31))
(define-fun let233 () Bool (= (mod (- let232 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let234 () Int (* let36 let36))
(define-fun let235 () Bool (= (mod (- let234 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let236 () Int (* let41 let41))
(define-fun let237 () Bool (= (mod (- let236 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let238 () Int (* let46 let46))
(define-fun let239 () Bool (= (mod (- let238 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let240 () Int (* let51 let51))
(define-fun let241 () Bool (= (mod (- let240 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let242 () Int (* let56 let56))
(define-fun let243 () Bool (= (mod (- let242 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let244 () Int fresh_pf12_div_q_bit10)
(define-fun let245 () Int (* let244 let69))
(define-fun let246 () Int fresh_pf11_div_q_bit9)
(define-fun let247 () Int (* let246 let73))
(define-fun let248 () Int fresh_pf10_div_q_bit8)
(define-fun let249 () Int (* let248 let77))
(define-fun let250 () Int fresh_pf9_div_q_bit7)
(define-fun let251 () Int (* let250 let81))
(define-fun let252 () Int fresh_pf8_div_q_bit6)
(define-fun let253 () Int (* let252 let85))
(define-fun let254 () Int fresh_pf7_div_q_bit5)
(define-fun let255 () Int (* let254 let89))
(define-fun let256 () Int fresh_pf6_div_q_bit4)
(define-fun let257 () Int (* let256 let93))
(define-fun let258 () Int fresh_pf5_div_q_bit3)
(define-fun let259 () Int (* let258 let97))
(define-fun let260 () Int fresh_pf4_div_q_bit2)
(define-fun let261 () Int (* let260 let101))
(define-fun let262 () Int fresh_pf3_div_q_bit1)
(define-fun let263 () Int (* let262 let105))
(define-fun let264 () Int fresh_pf2_div_q_bit0)
(define-fun let265 () Int (+ let264 let263 let261 let259 let257 let255 let253 let251 let249 let247 let245))
(define-fun let266 () Bool (= (mod (- let265 let165) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let267 () Int (* let244 let244))
(define-fun let268 () Bool (= (mod (- let267 let244) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let269 () Int (* let246 let246))
(define-fun let270 () Bool (= (mod (- let269 let246) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let271 () Int (* let248 let248))
(define-fun let272 () Bool (= (mod (- let271 let248) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let273 () Int (* let250 let250))
(define-fun let274 () Bool (= (mod (- let273 let250) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let275 () Int (* let252 let252))
(define-fun let276 () Bool (= (mod (- let275 let252) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let277 () Int (* let254 let254))
(define-fun let278 () Bool (= (mod (- let277 let254) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let279 () Int (* let256 let256))
(define-fun let280 () Bool (= (mod (- let279 let256) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let281 () Int (* let258 let258))
(define-fun let282 () Bool (= (mod (- let281 let258) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let283 () Int (* let260 let260))
(define-fun let284 () Bool (= (mod (- let283 let260) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let285 () Int (* let262 let262))
(define-fun let286 () Bool (= (mod (- let285 let262) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let287 () Int (* let264 let264))
(define-fun let288 () Bool (= (mod (- let287 let264) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let289 () Bool (and let288 let286 let284 let282 let280 let278 let276 let274 let272 let270 let268 let266 let243 let241 let239 let237 let235 let233 let231 let229 let227 let225 let223 let221 let209 let171 let168 let163 let161 let159 let157 let155 let153 let151 let149 let147 let145 let143 let141 let139 let67))
(define-fun let290 () Bool (=> let289 let61))
(define-fun let291 () Bool (not let290))
(define-fun let264!p () (Poly Int) (PConst fresh_pf2_div_q_bit0))
(define-fun let287!p () (Poly Int) (PMul let264!p let264!p))
(define-fun let262!p () (Poly Int) (PConst fresh_pf3_div_q_bit1))
(define-fun let285!p () (Poly Int) (PMul let262!p let262!p))
(define-fun let260!p () (Poly Int) (PConst fresh_pf4_div_q_bit2))
(define-fun let283!p () (Poly Int) (PMul let260!p let260!p))
(define-fun let258!p () (Poly Int) (PConst fresh_pf5_div_q_bit3))
(define-fun let281!p () (Poly Int) (PMul let258!p let258!p))
(define-fun let256!p () (Poly Int) (PConst fresh_pf6_div_q_bit4))
(define-fun let279!p () (Poly Int) (PMul let256!p let256!p))
(define-fun let254!p () (Poly Int) (PConst fresh_pf7_div_q_bit5))
(define-fun let277!p () (Poly Int) (PMul let254!p let254!p))
(define-fun let252!p () (Poly Int) (PConst fresh_pf8_div_q_bit6))
(define-fun let275!p () (Poly Int) (PMul let252!p let252!p))
(define-fun let250!p () (Poly Int) (PConst fresh_pf9_div_q_bit7))
(define-fun let273!p () (Poly Int) (PMul let250!p let250!p))
(define-fun let248!p () (Poly Int) (PConst fresh_pf10_div_q_bit8))
(define-fun let271!p () (Poly Int) (PMul let248!p let248!p))
(define-fun let246!p () (Poly Int) (PConst fresh_pf11_div_q_bit9))
(define-fun let269!p () (Poly Int) (PMul let246!p let246!p))
(define-fun let244!p () (Poly Int) (PConst fresh_pf12_div_q_bit10))
(define-fun let267!p () (Poly Int) (PMul let244!p let244!p))
(define-fun let105!p () (Poly Int) (PConst 2))
(define-fun let263!p () (Poly Int) (PMul let262!p let105!p))
(define-fun let101!p () (Poly Int) (PConst 4))
(define-fun let261!p () (Poly Int) (PMul let260!p let101!p))
(define-fun let97!p () (Poly Int) (PConst 8))
(define-fun let259!p () (Poly Int) (PMul let258!p let97!p))
(define-fun let93!p () (Poly Int) (PConst 16))
(define-fun let257!p () (Poly Int) (PMul let256!p let93!p))
(define-fun let89!p () (Poly Int) (PConst 32))
(define-fun let255!p () (Poly Int) (PMul let254!p let89!p))
(define-fun let85!p () (Poly Int) (PConst 64))
(define-fun let253!p () (Poly Int) (PMul let252!p let85!p))
(define-fun let81!p () (Poly Int) (PConst 128))
(define-fun let251!p () (Poly Int) (PMul let250!p let81!p))
(define-fun let77!p () (Poly Int) (PConst 256))
(define-fun let249!p () (Poly Int) (PMul let248!p let77!p))
(define-fun let73!p () (Poly Int) (PConst 512))
(define-fun let247!p () (Poly Int) (PMul let246!p let73!p))
(define-fun let69!p () (Poly Int) (PConst 1024))
(define-fun let245!p () (Poly Int) (PMul let244!p let69!p))
(define-fun let265!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let264!p let263!p) let261!p) let259!p) let257!p) let255!p) let253!p) let251!p) let249!p) let247!p) let245!p))
(define-fun let165!p () (Poly Int) (PConst fresh_pf0_div_q))
(define-fun let56!p () (Poly Int) (PConst fresh_pf13_div_r_bit0))
(define-fun let242!p () (Poly Int) (PMul let56!p let56!p))
(define-fun let51!p () (Poly Int) (PConst fresh_pf14_div_r_bit1))
(define-fun let240!p () (Poly Int) (PMul let51!p let51!p))
(define-fun let46!p () (Poly Int) (PConst fresh_pf15_div_r_bit2))
(define-fun let238!p () (Poly Int) (PMul let46!p let46!p))
(define-fun let41!p () (Poly Int) (PConst fresh_pf16_div_r_bit3))
(define-fun let236!p () (Poly Int) (PMul let41!p let41!p))
(define-fun let36!p () (Poly Int) (PConst fresh_pf17_div_r_bit4))
(define-fun let234!p () (Poly Int) (PMul let36!p let36!p))
(define-fun let31!p () (Poly Int) (PConst fresh_pf18_div_r_bit5))
(define-fun let232!p () (Poly Int) (PMul let31!p let31!p))
(define-fun let26!p () (Poly Int) (PConst fresh_pf19_div_r_bit6))
(define-fun let230!p () (Poly Int) (PMul let26!p let26!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf20_div_r_bit7))
(define-fun let228!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf21_div_r_bit8))
(define-fun let226!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let11!p () (Poly Int) (PConst fresh_pf22_div_r_bit9))
(define-fun let224!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf23_div_r_bit10))
(define-fun let222!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let219!p () (Poly Int) (PMul let51!p let105!p))
(define-fun let218!p () (Poly Int) (PMul let46!p let101!p))
(define-fun let217!p () (Poly Int) (PMul let41!p let97!p))
(define-fun let216!p () (Poly Int) (PMul let36!p let93!p))
(define-fun let215!p () (Poly Int) (PMul let31!p let89!p))
(define-fun let214!p () (Poly Int) (PMul let26!p let85!p))
(define-fun let213!p () (Poly Int) (PMul let21!p let81!p))
(define-fun let212!p () (Poly Int) (PMul let16!p let77!p))
(define-fun let211!p () (Poly Int) (PMul let11!p let73!p))
(define-fun let210!p () (Poly Int) (PMul let0!p let69!p))
(define-fun let220!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let56!p let219!p) let218!p) let217!p) let216!p) let215!p) let214!p) let213!p) let212!p) let211!p) let210!p))
(define-fun let114!p () (Poly Int) (PConst fresh_pf1_div_r))
(define-fun let2!p () (Poly Int) (PConst 1))
(define-fun let1!p () (Poly Int) (PConst 0))
(define-fun let111!p () (Poly Int) (PAdd (PMul (PConst sel_1) let2!p) (PMul (PSub (PConst 1) (PConst sel_1)) let1!p)))
(define-fun let108!p () (Poly Int) (PAdd (PMul (PConst sel_2) let105!p) (PMul (PSub (PConst 1) (PConst sel_2)) let1!p)))
(define-fun let104!p () (Poly Int) (PAdd (PMul (PConst sel_3) let101!p) (PMul (PSub (PConst 1) (PConst sel_3)) let1!p)))
(define-fun let100!p () (Poly Int) (PAdd (PMul (PConst sel_4) let97!p) (PMul (PSub (PConst 1) (PConst sel_4)) let1!p)))
(define-fun let96!p () (Poly Int) (PAdd (PMul (PConst sel_5) let93!p) (PMul (PSub (PConst 1) (PConst sel_5)) let1!p)))
(define-fun let92!p () (Poly Int) (PAdd (PMul (PConst sel_6) let89!p) (PMul (PSub (PConst 1) (PConst sel_6)) let1!p)))
(define-fun let88!p () (Poly Int) (PAdd (PMul (PConst sel_7) let85!p) (PMul (PSub (PConst 1) (PConst sel_7)) let1!p)))
(define-fun let84!p () (Poly Int) (PAdd (PMul (PConst sel_8) let81!p) (PMul (PSub (PConst 1) (PConst sel_8)) let1!p)))
(define-fun let80!p () (Poly Int) (PAdd (PMul (PConst sel_9) let77!p) (PMul (PSub (PConst 1) (PConst sel_9)) let1!p)))
(define-fun let76!p () (Poly Int) (PAdd (PMul (PConst sel_10) let73!p) (PMul (PSub (PConst 1) (PConst sel_10)) let1!p)))
(define-fun let72!p () (Poly Int) (PAdd (PMul (PConst sel_11) let69!p) (PMul (PSub (PConst 1) (PConst sel_11)) let1!p)))
(define-fun let112!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let111!p let108!p) let104!p) let100!p) let96!p) let92!p) let88!p) let84!p) let80!p) let76!p) let72!p))
(define-fun let208!p () (Poly Int) (PMul let165!p let112!p))
(define-fun let205!p () (Poly Int) (PAdd (PMul (PConst sel_12) let2!p) (PMul (PSub (PConst 1) (PConst sel_12)) let1!p)))
(define-fun let202!p () (Poly Int) (PAdd (PMul (PConst sel_13) let105!p) (PMul (PSub (PConst 1) (PConst sel_13)) let1!p)))
(define-fun let199!p () (Poly Int) (PAdd (PMul (PConst sel_14) let101!p) (PMul (PSub (PConst 1) (PConst sel_14)) let1!p)))
(define-fun let196!p () (Poly Int) (PAdd (PMul (PConst sel_15) let97!p) (PMul (PSub (PConst 1) (PConst sel_15)) let1!p)))
(define-fun let193!p () (Poly Int) (PAdd (PMul (PConst sel_16) let93!p) (PMul (PSub (PConst 1) (PConst sel_16)) let1!p)))
(define-fun let190!p () (Poly Int) (PAdd (PMul (PConst sel_17) let89!p) (PMul (PSub (PConst 1) (PConst sel_17)) let1!p)))
(define-fun let187!p () (Poly Int) (PAdd (PMul (PConst sel_18) let85!p) (PMul (PSub (PConst 1) (PConst sel_18)) let1!p)))
(define-fun let184!p () (Poly Int) (PAdd (PMul (PConst sel_19) let81!p) (PMul (PSub (PConst 1) (PConst sel_19)) let1!p)))
(define-fun let181!p () (Poly Int) (PAdd (PMul (PConst sel_20) let77!p) (PMul (PSub (PConst 1) (PConst sel_20)) let1!p)))
(define-fun let178!p () (Poly Int) (PAdd (PMul (PConst sel_21) let73!p) (PMul (PSub (PConst 1) (PConst sel_21)) let1!p)))
(define-fun let175!p () (Poly Int) (PAdd (PMul (PConst sel_22) let69!p) (PMul (PSub (PConst 1) (PConst sel_22)) let1!p)))
(define-fun let206!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let205!p let202!p) let199!p) let196!p) let193!p) let190!p) let187!p) let184!p) let181!p) let178!p) let175!p))
(define-fun let172!p () (Poly Int) (PNeg let114!p))
(define-fun let207!p () (Poly Int) (PAdd let206!p let172!p))
(define-fun let169!p () (Poly Int) (PConst fresh_pf24_is_zero_inv))
(define-fun let164!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581182466))
(define-fun let166!p () (Poly Int) (PAdd let165!p let164!p))
(define-fun let170!p () (Poly Int) (PMul let169!p let166!p))
(define-fun let63!p () (Poly Int) (PConst fresh_pf25_is_zero))
(define-fun let64!p () (Poly Int) (PNeg let63!p))
(define-fun let65!p () (Poly Int) (PAdd let64!p let2!p))
(define-fun let167!p () (Poly Int) (PMul let63!p let166!p))
(define-fun let137!p () (Poly Int) (PConst fresh_pf26_cmp_bit0))
(define-fun let162!p () (Poly Int) (PMul let137!p let137!p))
(define-fun let135!p () (Poly Int) (PConst fresh_pf27_cmp_bit1))
(define-fun let160!p () (Poly Int) (PMul let135!p let135!p))
(define-fun let133!p () (Poly Int) (PConst fresh_pf28_cmp_bit2))
(define-fun let158!p () (Poly Int) (PMul let133!p let133!p))
(define-fun let131!p () (Poly Int) (PConst fresh_pf29_cmp_bit3))
(define-fun let156!p () (Poly Int) (PMul let131!p let131!p))
(define-fun let129!p () (Poly Int) (PConst fresh_pf30_cmp_bit4))
(define-fun let154!p () (Poly Int) (PMul let129!p let129!p))
(define-fun let127!p () (Poly Int) (PConst fresh_pf31_cmp_bit5))
(define-fun let152!p () (Poly Int) (PMul let127!p let127!p))
(define-fun let125!p () (Poly Int) (PConst fresh_pf32_cmp_bit6))
(define-fun let150!p () (Poly Int) (PMul let125!p let125!p))
(define-fun let123!p () (Poly Int) (PConst fresh_pf33_cmp_bit7))
(define-fun let148!p () (Poly Int) (PMul let123!p let123!p))
(define-fun let121!p () (Poly Int) (PConst fresh_pf34_cmp_bit8))
(define-fun let146!p () (Poly Int) (PMul let121!p let121!p))
(define-fun let119!p () (Poly Int) (PConst fresh_pf35_cmp_bit9))
(define-fun let144!p () (Poly Int) (PMul let119!p let119!p))
(define-fun let117!p () (Poly Int) (PConst fresh_pf36_cmp_bit10))
(define-fun let142!p () (Poly Int) (PMul let117!p let117!p))
(define-fun let62!p () (Poly Int) (PConst fresh_pf37_cmp_bit11))
(define-fun let140!p () (Poly Int) (PMul let62!p let62!p))
(define-fun let136!p () (Poly Int) (PMul let135!p let105!p))
(define-fun let134!p () (Poly Int) (PMul let133!p let101!p))
(define-fun let132!p () (Poly Int) (PMul let131!p let97!p))
(define-fun let130!p () (Poly Int) (PMul let129!p let93!p))
(define-fun let128!p () (Poly Int) (PMul let127!p let89!p))
(define-fun let126!p () (Poly Int) (PMul let125!p let85!p))
(define-fun let124!p () (Poly Int) (PMul let123!p let81!p))
(define-fun let122!p () (Poly Int) (PMul let121!p let77!p))
(define-fun let120!p () (Poly Int) (PMul let119!p let73!p))
(define-fun let118!p () (Poly Int) (PMul let117!p let69!p))
(define-fun let68!p () (Poly Int) (PConst 2048))
(define-fun let116!p () (Poly Int) (PMul let62!p let68!p))
(define-fun let138!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let137!p let136!p) let134!p) let132!p) let130!p) let128!p) let126!p) let124!p) let122!p) let120!p) let118!p) let116!p))
(define-fun let113!p () (Poly Int) (PNeg let112!p))
(define-fun let115!p () (Poly Int) (PAdd (PAdd let114!p let113!p) let68!p))
(define-fun let66!p () (Poly Int) (PMul let65!p let62!p))
; native part
(assert (>= fresh_pf23_div_r_bit10 0)) ; native 0
(assert (< fresh_pf23_div_r_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf22_div_r_bit9 0)) ; native 2
(assert (< fresh_pf22_div_r_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf21_div_r_bit8 0)) ; native 4
(assert (< fresh_pf21_div_r_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf20_div_r_bit7 0)) ; native 6
(assert (< fresh_pf20_div_r_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf19_div_r_bit6 0)) ; native 8
(assert (< fresh_pf19_div_r_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf18_div_r_bit5 0)) ; native 10
(assert (< fresh_pf18_div_r_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf17_div_r_bit4 0)) ; native 12
(assert (< fresh_pf17_div_r_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf16_div_r_bit3 0)) ; native 14
(assert (< fresh_pf16_div_r_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf15_div_r_bit2 0)) ; native 16
(assert (< fresh_pf15_div_r_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf14_div_r_bit1 0)) ; native 18
(assert (< fresh_pf14_div_r_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf13_div_r_bit0 0)) ; native 20
(assert (< fresh_pf13_div_r_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf37_cmp_bit11 0)) ; native 22
(assert (< fresh_pf37_cmp_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf25_is_zero 0)) ; native 24
(assert (< fresh_pf25_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf1_div_r 0)) ; native 26
(assert (< fresh_pf1_div_r 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf36_cmp_bit10 0)) ; native 28
(assert (< fresh_pf36_cmp_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf35_cmp_bit9 0)) ; native 30
(assert (< fresh_pf35_cmp_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf34_cmp_bit8 0)) ; native 32
(assert (< fresh_pf34_cmp_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf33_cmp_bit7 0)) ; native 34
(assert (< fresh_pf33_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf32_cmp_bit6 0)) ; native 36
(assert (< fresh_pf32_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf31_cmp_bit5 0)) ; native 38
(assert (< fresh_pf31_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= fresh_pf30_cmp_bit4 0)) ; native 40
(assert (< fresh_pf30_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= fresh_pf29_cmp_bit3 0)) ; native 42
(assert (< fresh_pf29_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= fresh_pf28_cmp_bit2 0)) ; native 44
(assert (< fresh_pf28_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= fresh_pf27_cmp_bit1 0)) ; native 46
(assert (< fresh_pf27_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= fresh_pf26_cmp_bit0 0)) ; native 48
(assert (< fresh_pf26_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= fresh_pf0_div_q 0)) ; native 50
(assert (< fresh_pf0_div_q 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= fresh_pf24_is_zero_inv 0)) ; native 52
(assert (< fresh_pf24_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= fresh_pf12_div_q_bit10 0)) ; native 54
(assert (< fresh_pf12_div_q_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= fresh_pf11_div_q_bit9 0)) ; native 56
(assert (< fresh_pf11_div_q_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= fresh_pf10_div_q_bit8 0)) ; native 58
(assert (< fresh_pf10_div_q_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= fresh_pf9_div_q_bit7 0)) ; native 60
(assert (< fresh_pf9_div_q_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= fresh_pf8_div_q_bit6 0)) ; native 62
(assert (< fresh_pf8_div_q_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= fresh_pf7_div_q_bit5 0)) ; native 64
(assert (< fresh_pf7_div_q_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= fresh_pf6_div_q_bit4 0)) ; native 66
(assert (< fresh_pf6_div_q_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= fresh_pf5_div_q_bit3 0)) ; native 68
(assert (< fresh_pf5_div_q_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= fresh_pf4_div_q_bit2 0)) ; native 70
(assert (< fresh_pf4_div_q_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= fresh_pf3_div_q_bit1 0)) ; native 72
(assert (< fresh_pf3_div_q_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= fresh_pf2_div_q_bit0 0)) ; native 74
(assert (< fresh_pf2_div_q_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert let288) ; native 76
(assert let286) ; native 77
(assert let284) ; native 78
(assert let282) ; native 79
(assert let280) ; native 80
(assert let278) ; native 81
(assert let276) ; native 82
(assert let274) ; native 83
(assert let272) ; native 84
(assert let270) ; native 85
(assert let268) ; native 86
(assert let266) ; native 87
(assert let243) ; native 88
(assert let241) ; native 89
(assert let239) ; native 90
(assert let237) ; native 91
(assert let235) ; native 92
(assert let233) ; native 93
(assert let231) ; native 94
(assert let229) ; native 95
(assert let227) ; native 96
(assert let225) ; native 97
(assert let223) ; native 98
(assert let221) ; native 99
(assert let209) ; native 100
(assert let171) ; native 101
(assert let168) ; native 102
(assert let163) ; native 103
(assert let161) ; native 104
(assert let159) ; native 105
(assert let157) ; native 106
(assert let155) ; native 107
(assert let153) ; native 108
(assert let151) ; native 109
(assert let149) ; native 110
(assert let147) ; native 111
(assert let145) ; native 112
(assert let143) ; native 113
(assert let141) ; native 114
(assert let139) ; native 115
(assert let67) ; native 116
(assert (not let61)) ; native 117
; selector definitions
(assert (= sel_1 (ite let110 1 0))) ; def sel_1
(assert (= sel_2 (ite let107 1 0))) ; def sel_2
(assert (= sel_3 (ite let103 1 0))) ; def sel_3
(assert (= sel_4 (ite let99 1 0))) ; def sel_4
(assert (= sel_5 (ite let95 1 0))) ; def sel_5
(assert (= sel_6 (ite let91 1 0))) ; def sel_6
(assert (= sel_7 (ite let87 1 0))) ; def sel_7
(assert (= sel_8 (ite let83 1 0))) ; def sel_8
(assert (= sel_9 (ite let79 1 0))) ; def sel_9
(assert (= sel_10 (ite let75 1 0))) ; def sel_10
(assert (= sel_11 (ite let71 1 0))) ; def sel_11
(assert (= sel_12 (ite let204 1 0))) ; def sel_12
(assert (= sel_13 (ite let201 1 0))) ; def sel_13
(assert (= sel_14 (ite let198 1 0))) ; def sel_14
(assert (= sel_15 (ite let195 1 0))) ; def sel_15
(assert (= sel_16 (ite let192 1 0))) ; def sel_16
(assert (= sel_17 (ite let189 1 0))) ; def sel_17
(assert (= sel_18 (ite let186 1 0))) ; def sel_18
(assert (= sel_19 (ite let183 1 0))) ; def sel_19
(assert (= sel_20 (ite let180 1 0))) ; def sel_20
(assert (= sel_21 (ite let177 1 0))) ; def sel_21
(assert (= sel_22 (ite let174 1 0))) ; def sel_22
; algebraic part
(assert (eqmodP1 let287!p let264!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 76
(assert (eqmodP1 let285!p let262!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 77
(assert (eqmodP1 let283!p let260!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 78
(assert (eqmodP1 let281!p let258!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 79
(assert (eqmodP1 let279!p let256!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 80
(assert (eqmodP1 let277!p let254!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 81
(assert (eqmodP1 let275!p let252!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 82
(assert (eqmodP1 let273!p let250!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 83
(assert (eqmodP1 let271!p let248!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 84
(assert (eqmodP1 let269!p let246!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 85
(assert (eqmodP1 let267!p let244!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 86
(assert (eqmodP1 let265!p let165!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 87
(assert (eqmodP1 let242!p let56!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 88
(assert (eqmodP1 let240!p let51!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 89
(assert (eqmodP1 let238!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 90
(assert (eqmodP1 let236!p let41!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 91
(assert (eqmodP1 let234!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 92
(assert (eqmodP1 let232!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 93
(assert (eqmodP1 let230!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 94
(assert (eqmodP1 let228!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 95
(assert (eqmodP1 let226!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 96
(assert (eqmodP1 let224!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 97
(assert (eqmodP1 let222!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 98
(assert (eqmodP1 let220!p let114!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 99
(assert (eqmodP1 let208!p let207!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 100
(assert (eqmodP1 let170!p let65!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 101
(assert (eqmodP1 let167!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 102
(assert (eqmodP1 let162!p let137!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 103
(assert (eqmodP1 let160!p let135!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 104
(assert (eqmodP1 let158!p let133!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 105
(assert (eqmodP1 let156!p let131!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 106
(assert (eqmodP1 let154!p let129!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 107
(assert (eqmodP1 let152!p let127!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 108
(assert (eqmodP1 let150!p let125!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 109
(assert (eqmodP1 let148!p let123!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 110
(assert (eqmodP1 let146!p let121!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 111
(assert (eqmodP1 let144!p let119!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 112
(assert (eqmodP1 let142!p let117!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 113
(assert (eqmodP1 let140!p let62!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 114
(assert (eqmodP1 let138!p let115!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 115
(assert (eqmodP1 let66!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 116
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
(check-sat)
(exit)
