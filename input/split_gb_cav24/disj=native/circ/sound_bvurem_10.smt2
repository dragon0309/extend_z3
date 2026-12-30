; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvurem_10.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 38/38/38/38 disj 0/0/0/0 neg 1/0/1/0 other 70/0/70/0; selectors 20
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
(declare-fun fresh_pf21_div_r_bit9 () Int)
(declare-fun b () (_ BitVec 10))
(declare-fun a () (_ BitVec 10))
(declare-fun fresh_pf20_div_r_bit8 () Int)
(declare-fun fresh_pf19_div_r_bit7 () Int)
(declare-fun fresh_pf18_div_r_bit6 () Int)
(declare-fun fresh_pf17_div_r_bit5 () Int)
(declare-fun fresh_pf16_div_r_bit4 () Int)
(declare-fun fresh_pf15_div_r_bit3 () Int)
(declare-fun fresh_pf14_div_r_bit2 () Int)
(declare-fun fresh_pf13_div_r_bit1 () Int)
(declare-fun fresh_pf12_div_r_bit0 () Int)
(declare-fun fresh_pf34_cmp_bit10 () Int)
(declare-fun fresh_pf23_is_zero () Int)
(declare-fun fresh_pf1_div_r () Int)
(declare-fun fresh_pf33_cmp_bit9 () Int)
(declare-fun fresh_pf32_cmp_bit8 () Int)
(declare-fun fresh_pf31_cmp_bit7 () Int)
(declare-fun fresh_pf30_cmp_bit6 () Int)
(declare-fun fresh_pf29_cmp_bit5 () Int)
(declare-fun fresh_pf28_cmp_bit4 () Int)
(declare-fun fresh_pf27_cmp_bit3 () Int)
(declare-fun fresh_pf26_cmp_bit2 () Int)
(declare-fun fresh_pf25_cmp_bit1 () Int)
(declare-fun fresh_pf24_cmp_bit0 () Int)
(declare-fun fresh_pf0_div_q () Int)
(declare-fun fresh_pf22_is_zero_inv () Int)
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
(define-fun let0 () Int fresh_pf21_div_r_bit9)
(define-fun let1 () Int 0)
(define-fun let2 () Int 1)
(define-fun let3 () (_ BitVec 1) #b1)
(define-fun let4 () (_ BitVec 10) b)
(define-fun let5 () (_ BitVec 10) a)
(define-fun let6 () (_ BitVec 10) (bvurem let5 let4))
(define-fun let7 () (_ BitVec 1) ((_ extract 9 9) let6))
(define-fun let8 () Bool (= let7 let3))
(define-fun let9 () Int (ite let8 let2 let1))
(define-fun let10 () Bool (= (mod (- let9 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let11 () Int fresh_pf20_div_r_bit8)
(define-fun let12 () (_ BitVec 1) ((_ extract 8 8) let6))
(define-fun let13 () Bool (= let12 let3))
(define-fun let14 () Int (ite let13 let2 let1))
(define-fun let15 () Bool (= (mod (- let14 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Int fresh_pf19_div_r_bit7)
(define-fun let17 () (_ BitVec 1) ((_ extract 7 7) let6))
(define-fun let18 () Bool (= let17 let3))
(define-fun let19 () Int (ite let18 let2 let1))
(define-fun let20 () Bool (= (mod (- let19 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int fresh_pf18_div_r_bit6)
(define-fun let22 () (_ BitVec 1) ((_ extract 6 6) let6))
(define-fun let23 () Bool (= let22 let3))
(define-fun let24 () Int (ite let23 let2 let1))
(define-fun let25 () Bool (= (mod (- let24 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Int fresh_pf17_div_r_bit5)
(define-fun let27 () (_ BitVec 1) ((_ extract 5 5) let6))
(define-fun let28 () Bool (= let27 let3))
(define-fun let29 () Int (ite let28 let2 let1))
(define-fun let30 () Bool (= (mod (- let29 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Int fresh_pf16_div_r_bit4)
(define-fun let32 () (_ BitVec 1) ((_ extract 4 4) let6))
(define-fun let33 () Bool (= let32 let3))
(define-fun let34 () Int (ite let33 let2 let1))
(define-fun let35 () Bool (= (mod (- let34 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let36 () Int fresh_pf15_div_r_bit3)
(define-fun let37 () (_ BitVec 1) ((_ extract 3 3) let6))
(define-fun let38 () Bool (= let37 let3))
(define-fun let39 () Int (ite let38 let2 let1))
(define-fun let40 () Bool (= (mod (- let39 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Int fresh_pf14_div_r_bit2)
(define-fun let42 () (_ BitVec 1) ((_ extract 2 2) let6))
(define-fun let43 () Bool (= let42 let3))
(define-fun let44 () Int (ite let43 let2 let1))
(define-fun let45 () Bool (= (mod (- let44 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Int fresh_pf13_div_r_bit1)
(define-fun let47 () (_ BitVec 1) ((_ extract 1 1) let6))
(define-fun let48 () Bool (= let47 let3))
(define-fun let49 () Int (ite let48 let2 let1))
(define-fun let50 () Bool (= (mod (- let49 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let51 () Int fresh_pf12_div_r_bit0)
(define-fun let52 () (_ BitVec 1) ((_ extract 0 0) let6))
(define-fun let53 () Bool (= let52 let3))
(define-fun let54 () Int (ite let53 let2 let1))
(define-fun let55 () Bool (= (mod (- let54 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let56 () Bool (and let55 let50 let45 let40 let35 let30 let25 let20 let15 let10))
(define-fun let57 () Int fresh_pf34_cmp_bit10)
(define-fun let58 () Int fresh_pf23_is_zero)
(define-fun let59 () Int (- let58))
(define-fun let60 () Int (+ let59 let2))
(define-fun let61 () Int (* let60 let57))
(define-fun let62 () Bool (= (mod (- let61 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let63 () Int 1024)
(define-fun let64 () Int 512)
(define-fun let65 () (_ BitVec 1) ((_ extract 9 9) let4))
(define-fun let66 () Bool (= let65 let3))
(define-fun let67 () Int (ite let66 let64 let1))
(define-fun let68 () Int 256)
(define-fun let69 () (_ BitVec 1) ((_ extract 8 8) let4))
(define-fun let70 () Bool (= let69 let3))
(define-fun let71 () Int (ite let70 let68 let1))
(define-fun let72 () Int 128)
(define-fun let73 () (_ BitVec 1) ((_ extract 7 7) let4))
(define-fun let74 () Bool (= let73 let3))
(define-fun let75 () Int (ite let74 let72 let1))
(define-fun let76 () Int 64)
(define-fun let77 () (_ BitVec 1) ((_ extract 6 6) let4))
(define-fun let78 () Bool (= let77 let3))
(define-fun let79 () Int (ite let78 let76 let1))
(define-fun let80 () Int 32)
(define-fun let81 () (_ BitVec 1) ((_ extract 5 5) let4))
(define-fun let82 () Bool (= let81 let3))
(define-fun let83 () Int (ite let82 let80 let1))
(define-fun let84 () Int 16)
(define-fun let85 () (_ BitVec 1) ((_ extract 4 4) let4))
(define-fun let86 () Bool (= let85 let3))
(define-fun let87 () Int (ite let86 let84 let1))
(define-fun let88 () Int 8)
(define-fun let89 () (_ BitVec 1) ((_ extract 3 3) let4))
(define-fun let90 () Bool (= let89 let3))
(define-fun let91 () Int (ite let90 let88 let1))
(define-fun let92 () Int 4)
(define-fun let93 () (_ BitVec 1) ((_ extract 2 2) let4))
(define-fun let94 () Bool (= let93 let3))
(define-fun let95 () Int (ite let94 let92 let1))
(define-fun let96 () Int 2)
(define-fun let97 () (_ BitVec 1) ((_ extract 1 1) let4))
(define-fun let98 () Bool (= let97 let3))
(define-fun let99 () Int (ite let98 let96 let1))
(define-fun let100 () (_ BitVec 1) ((_ extract 0 0) let4))
(define-fun let101 () Bool (= let100 let3))
(define-fun let102 () Int (ite let101 let2 let1))
(define-fun let103 () Int (+ let102 let99 let95 let91 let87 let83 let79 let75 let71 let67))
(define-fun let104 () Int (- let103))
(define-fun let105 () Int fresh_pf1_div_r)
(define-fun let106 () Int (+ let105 let104 let63))
(define-fun let107 () Int (* let57 let63))
(define-fun let108 () Int fresh_pf33_cmp_bit9)
(define-fun let109 () Int (* let108 let64))
(define-fun let110 () Int fresh_pf32_cmp_bit8)
(define-fun let111 () Int (* let110 let68))
(define-fun let112 () Int fresh_pf31_cmp_bit7)
(define-fun let113 () Int (* let112 let72))
(define-fun let114 () Int fresh_pf30_cmp_bit6)
(define-fun let115 () Int (* let114 let76))
(define-fun let116 () Int fresh_pf29_cmp_bit5)
(define-fun let117 () Int (* let116 let80))
(define-fun let118 () Int fresh_pf28_cmp_bit4)
(define-fun let119 () Int (* let118 let84))
(define-fun let120 () Int fresh_pf27_cmp_bit3)
(define-fun let121 () Int (* let120 let88))
(define-fun let122 () Int fresh_pf26_cmp_bit2)
(define-fun let123 () Int (* let122 let92))
(define-fun let124 () Int fresh_pf25_cmp_bit1)
(define-fun let125 () Int (* let124 let96))
(define-fun let126 () Int fresh_pf24_cmp_bit0)
(define-fun let127 () Int (+ let126 let125 let123 let121 let119 let117 let115 let113 let111 let109 let107))
(define-fun let128 () Bool (= (mod (- let127 let106) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let129 () Int (* let57 let57))
(define-fun let130 () Bool (= (mod (- let129 let57) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let131 () Int (* let108 let108))
(define-fun let132 () Bool (= (mod (- let131 let108) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let133 () Int (* let110 let110))
(define-fun let134 () Bool (= (mod (- let133 let110) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let135 () Int (* let112 let112))
(define-fun let136 () Bool (= (mod (- let135 let112) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let137 () Int (* let114 let114))
(define-fun let138 () Bool (= (mod (- let137 let114) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let139 () Int (* let116 let116))
(define-fun let140 () Bool (= (mod (- let139 let116) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let141 () Int (* let118 let118))
(define-fun let142 () Bool (= (mod (- let141 let118) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let143 () Int (* let120 let120))
(define-fun let144 () Bool (= (mod (- let143 let120) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let145 () Int (* let122 let122))
(define-fun let146 () Bool (= (mod (- let145 let122) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let147 () Int (* let124 let124))
(define-fun let148 () Bool (= (mod (- let147 let124) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let149 () Int (* let126 let126))
(define-fun let150 () Bool (= (mod (- let149 let126) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let151 () Int 52435875175126190479447740508185965837690552500527637822603658699938581183490)
(define-fun let152 () Int fresh_pf0_div_q)
(define-fun let153 () Int (+ let152 let151))
(define-fun let154 () Int (* let58 let153))
(define-fun let155 () Bool (= (mod (- let154 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let156 () Int fresh_pf22_is_zero_inv)
(define-fun let157 () Int (* let156 let153))
(define-fun let158 () Bool (= (mod (- let157 let60) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let159 () Int (- let105))
(define-fun let160 () (_ BitVec 1) ((_ extract 9 9) let5))
(define-fun let161 () Bool (= let160 let3))
(define-fun let162 () Int (ite let161 let64 let1))
(define-fun let163 () (_ BitVec 1) ((_ extract 8 8) let5))
(define-fun let164 () Bool (= let163 let3))
(define-fun let165 () Int (ite let164 let68 let1))
(define-fun let166 () (_ BitVec 1) ((_ extract 7 7) let5))
(define-fun let167 () Bool (= let166 let3))
(define-fun let168 () Int (ite let167 let72 let1))
(define-fun let169 () (_ BitVec 1) ((_ extract 6 6) let5))
(define-fun let170 () Bool (= let169 let3))
(define-fun let171 () Int (ite let170 let76 let1))
(define-fun let172 () (_ BitVec 1) ((_ extract 5 5) let5))
(define-fun let173 () Bool (= let172 let3))
(define-fun let174 () Int (ite let173 let80 let1))
(define-fun let175 () (_ BitVec 1) ((_ extract 4 4) let5))
(define-fun let176 () Bool (= let175 let3))
(define-fun let177 () Int (ite let176 let84 let1))
(define-fun let178 () (_ BitVec 1) ((_ extract 3 3) let5))
(define-fun let179 () Bool (= let178 let3))
(define-fun let180 () Int (ite let179 let88 let1))
(define-fun let181 () (_ BitVec 1) ((_ extract 2 2) let5))
(define-fun let182 () Bool (= let181 let3))
(define-fun let183 () Int (ite let182 let92 let1))
(define-fun let184 () (_ BitVec 1) ((_ extract 1 1) let5))
(define-fun let185 () Bool (= let184 let3))
(define-fun let186 () Int (ite let185 let96 let1))
(define-fun let187 () (_ BitVec 1) ((_ extract 0 0) let5))
(define-fun let188 () Bool (= let187 let3))
(define-fun let189 () Int (ite let188 let2 let1))
(define-fun let190 () Int (+ let189 let186 let183 let180 let177 let174 let171 let168 let165 let162))
(define-fun let191 () Int (+ let190 let159))
(define-fun let192 () Int (* let152 let103))
(define-fun let193 () Bool (= (mod (- let192 let191) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let194 () Int (* let0 let64))
(define-fun let195 () Int (* let11 let68))
(define-fun let196 () Int (* let16 let72))
(define-fun let197 () Int (* let21 let76))
(define-fun let198 () Int (* let26 let80))
(define-fun let199 () Int (* let31 let84))
(define-fun let200 () Int (* let36 let88))
(define-fun let201 () Int (* let41 let92))
(define-fun let202 () Int (* let46 let96))
(define-fun let203 () Int (+ let51 let202 let201 let200 let199 let198 let197 let196 let195 let194))
(define-fun let204 () Bool (= (mod (- let203 let105) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let205 () Int (* let0 let0))
(define-fun let206 () Bool (= (mod (- let205 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let207 () Int (* let11 let11))
(define-fun let208 () Bool (= (mod (- let207 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let209 () Int (* let16 let16))
(define-fun let210 () Bool (= (mod (- let209 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let211 () Int (* let21 let21))
(define-fun let212 () Bool (= (mod (- let211 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let213 () Int (* let26 let26))
(define-fun let214 () Bool (= (mod (- let213 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let215 () Int (* let31 let31))
(define-fun let216 () Bool (= (mod (- let215 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let217 () Int (* let36 let36))
(define-fun let218 () Bool (= (mod (- let217 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let219 () Int (* let41 let41))
(define-fun let220 () Bool (= (mod (- let219 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let221 () Int (* let46 let46))
(define-fun let222 () Bool (= (mod (- let221 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let223 () Int (* let51 let51))
(define-fun let224 () Bool (= (mod (- let223 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let225 () Int fresh_pf11_div_q_bit9)
(define-fun let226 () Int (* let225 let64))
(define-fun let227 () Int fresh_pf10_div_q_bit8)
(define-fun let228 () Int (* let227 let68))
(define-fun let229 () Int fresh_pf9_div_q_bit7)
(define-fun let230 () Int (* let229 let72))
(define-fun let231 () Int fresh_pf8_div_q_bit6)
(define-fun let232 () Int (* let231 let76))
(define-fun let233 () Int fresh_pf7_div_q_bit5)
(define-fun let234 () Int (* let233 let80))
(define-fun let235 () Int fresh_pf6_div_q_bit4)
(define-fun let236 () Int (* let235 let84))
(define-fun let237 () Int fresh_pf5_div_q_bit3)
(define-fun let238 () Int (* let237 let88))
(define-fun let239 () Int fresh_pf4_div_q_bit2)
(define-fun let240 () Int (* let239 let92))
(define-fun let241 () Int fresh_pf3_div_q_bit1)
(define-fun let242 () Int (* let241 let96))
(define-fun let243 () Int fresh_pf2_div_q_bit0)
(define-fun let244 () Int (+ let243 let242 let240 let238 let236 let234 let232 let230 let228 let226))
(define-fun let245 () Bool (= (mod (- let244 let152) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let246 () Int (* let225 let225))
(define-fun let247 () Bool (= (mod (- let246 let225) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let248 () Int (* let227 let227))
(define-fun let249 () Bool (= (mod (- let248 let227) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let250 () Int (* let229 let229))
(define-fun let251 () Bool (= (mod (- let250 let229) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let252 () Int (* let231 let231))
(define-fun let253 () Bool (= (mod (- let252 let231) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let254 () Int (* let233 let233))
(define-fun let255 () Bool (= (mod (- let254 let233) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let256 () Int (* let235 let235))
(define-fun let257 () Bool (= (mod (- let256 let235) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let258 () Int (* let237 let237))
(define-fun let259 () Bool (= (mod (- let258 let237) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let260 () Int (* let239 let239))
(define-fun let261 () Bool (= (mod (- let260 let239) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let262 () Int (* let241 let241))
(define-fun let263 () Bool (= (mod (- let262 let241) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let264 () Int (* let243 let243))
(define-fun let265 () Bool (= (mod (- let264 let243) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let266 () Bool (and let265 let263 let261 let259 let257 let255 let253 let251 let249 let247 let245 let224 let222 let220 let218 let216 let214 let212 let210 let208 let206 let204 let193 let158 let155 let150 let148 let146 let144 let142 let140 let138 let136 let134 let132 let130 let128 let62))
(define-fun let267 () Bool (=> let266 let56))
(define-fun let268 () Bool (not let267))
(define-fun let243!p () (Poly Int) (PConst fresh_pf2_div_q_bit0))
(define-fun let264!p () (Poly Int) (PMul let243!p let243!p))
(define-fun let241!p () (Poly Int) (PConst fresh_pf3_div_q_bit1))
(define-fun let262!p () (Poly Int) (PMul let241!p let241!p))
(define-fun let239!p () (Poly Int) (PConst fresh_pf4_div_q_bit2))
(define-fun let260!p () (Poly Int) (PMul let239!p let239!p))
(define-fun let237!p () (Poly Int) (PConst fresh_pf5_div_q_bit3))
(define-fun let258!p () (Poly Int) (PMul let237!p let237!p))
(define-fun let235!p () (Poly Int) (PConst fresh_pf6_div_q_bit4))
(define-fun let256!p () (Poly Int) (PMul let235!p let235!p))
(define-fun let233!p () (Poly Int) (PConst fresh_pf7_div_q_bit5))
(define-fun let254!p () (Poly Int) (PMul let233!p let233!p))
(define-fun let231!p () (Poly Int) (PConst fresh_pf8_div_q_bit6))
(define-fun let252!p () (Poly Int) (PMul let231!p let231!p))
(define-fun let229!p () (Poly Int) (PConst fresh_pf9_div_q_bit7))
(define-fun let250!p () (Poly Int) (PMul let229!p let229!p))
(define-fun let227!p () (Poly Int) (PConst fresh_pf10_div_q_bit8))
(define-fun let248!p () (Poly Int) (PMul let227!p let227!p))
(define-fun let225!p () (Poly Int) (PConst fresh_pf11_div_q_bit9))
(define-fun let246!p () (Poly Int) (PMul let225!p let225!p))
(define-fun let96!p () (Poly Int) (PConst 2))
(define-fun let242!p () (Poly Int) (PMul let241!p let96!p))
(define-fun let92!p () (Poly Int) (PConst 4))
(define-fun let240!p () (Poly Int) (PMul let239!p let92!p))
(define-fun let88!p () (Poly Int) (PConst 8))
(define-fun let238!p () (Poly Int) (PMul let237!p let88!p))
(define-fun let84!p () (Poly Int) (PConst 16))
(define-fun let236!p () (Poly Int) (PMul let235!p let84!p))
(define-fun let80!p () (Poly Int) (PConst 32))
(define-fun let234!p () (Poly Int) (PMul let233!p let80!p))
(define-fun let76!p () (Poly Int) (PConst 64))
(define-fun let232!p () (Poly Int) (PMul let231!p let76!p))
(define-fun let72!p () (Poly Int) (PConst 128))
(define-fun let230!p () (Poly Int) (PMul let229!p let72!p))
(define-fun let68!p () (Poly Int) (PConst 256))
(define-fun let228!p () (Poly Int) (PMul let227!p let68!p))
(define-fun let64!p () (Poly Int) (PConst 512))
(define-fun let226!p () (Poly Int) (PMul let225!p let64!p))
(define-fun let244!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let243!p let242!p) let240!p) let238!p) let236!p) let234!p) let232!p) let230!p) let228!p) let226!p))
(define-fun let152!p () (Poly Int) (PConst fresh_pf0_div_q))
(define-fun let51!p () (Poly Int) (PConst fresh_pf12_div_r_bit0))
(define-fun let223!p () (Poly Int) (PMul let51!p let51!p))
(define-fun let46!p () (Poly Int) (PConst fresh_pf13_div_r_bit1))
(define-fun let221!p () (Poly Int) (PMul let46!p let46!p))
(define-fun let41!p () (Poly Int) (PConst fresh_pf14_div_r_bit2))
(define-fun let219!p () (Poly Int) (PMul let41!p let41!p))
(define-fun let36!p () (Poly Int) (PConst fresh_pf15_div_r_bit3))
(define-fun let217!p () (Poly Int) (PMul let36!p let36!p))
(define-fun let31!p () (Poly Int) (PConst fresh_pf16_div_r_bit4))
(define-fun let215!p () (Poly Int) (PMul let31!p let31!p))
(define-fun let26!p () (Poly Int) (PConst fresh_pf17_div_r_bit5))
(define-fun let213!p () (Poly Int) (PMul let26!p let26!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf18_div_r_bit6))
(define-fun let211!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf19_div_r_bit7))
(define-fun let209!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let11!p () (Poly Int) (PConst fresh_pf20_div_r_bit8))
(define-fun let207!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf21_div_r_bit9))
(define-fun let205!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let202!p () (Poly Int) (PMul let46!p let96!p))
(define-fun let201!p () (Poly Int) (PMul let41!p let92!p))
(define-fun let200!p () (Poly Int) (PMul let36!p let88!p))
(define-fun let199!p () (Poly Int) (PMul let31!p let84!p))
(define-fun let198!p () (Poly Int) (PMul let26!p let80!p))
(define-fun let197!p () (Poly Int) (PMul let21!p let76!p))
(define-fun let196!p () (Poly Int) (PMul let16!p let72!p))
(define-fun let195!p () (Poly Int) (PMul let11!p let68!p))
(define-fun let194!p () (Poly Int) (PMul let0!p let64!p))
(define-fun let203!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let51!p let202!p) let201!p) let200!p) let199!p) let198!p) let197!p) let196!p) let195!p) let194!p))
(define-fun let105!p () (Poly Int) (PConst fresh_pf1_div_r))
(define-fun let2!p () (Poly Int) (PConst 1))
(define-fun let1!p () (Poly Int) (PConst 0))
(define-fun let102!p () (Poly Int) (PAdd (PMul (PConst sel_1) let2!p) (PMul (PSub (PConst 1) (PConst sel_1)) let1!p)))
(define-fun let99!p () (Poly Int) (PAdd (PMul (PConst sel_2) let96!p) (PMul (PSub (PConst 1) (PConst sel_2)) let1!p)))
(define-fun let95!p () (Poly Int) (PAdd (PMul (PConst sel_3) let92!p) (PMul (PSub (PConst 1) (PConst sel_3)) let1!p)))
(define-fun let91!p () (Poly Int) (PAdd (PMul (PConst sel_4) let88!p) (PMul (PSub (PConst 1) (PConst sel_4)) let1!p)))
(define-fun let87!p () (Poly Int) (PAdd (PMul (PConst sel_5) let84!p) (PMul (PSub (PConst 1) (PConst sel_5)) let1!p)))
(define-fun let83!p () (Poly Int) (PAdd (PMul (PConst sel_6) let80!p) (PMul (PSub (PConst 1) (PConst sel_6)) let1!p)))
(define-fun let79!p () (Poly Int) (PAdd (PMul (PConst sel_7) let76!p) (PMul (PSub (PConst 1) (PConst sel_7)) let1!p)))
(define-fun let75!p () (Poly Int) (PAdd (PMul (PConst sel_8) let72!p) (PMul (PSub (PConst 1) (PConst sel_8)) let1!p)))
(define-fun let71!p () (Poly Int) (PAdd (PMul (PConst sel_9) let68!p) (PMul (PSub (PConst 1) (PConst sel_9)) let1!p)))
(define-fun let67!p () (Poly Int) (PAdd (PMul (PConst sel_10) let64!p) (PMul (PSub (PConst 1) (PConst sel_10)) let1!p)))
(define-fun let103!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let102!p let99!p) let95!p) let91!p) let87!p) let83!p) let79!p) let75!p) let71!p) let67!p))
(define-fun let192!p () (Poly Int) (PMul let152!p let103!p))
(define-fun let189!p () (Poly Int) (PAdd (PMul (PConst sel_11) let2!p) (PMul (PSub (PConst 1) (PConst sel_11)) let1!p)))
(define-fun let186!p () (Poly Int) (PAdd (PMul (PConst sel_12) let96!p) (PMul (PSub (PConst 1) (PConst sel_12)) let1!p)))
(define-fun let183!p () (Poly Int) (PAdd (PMul (PConst sel_13) let92!p) (PMul (PSub (PConst 1) (PConst sel_13)) let1!p)))
(define-fun let180!p () (Poly Int) (PAdd (PMul (PConst sel_14) let88!p) (PMul (PSub (PConst 1) (PConst sel_14)) let1!p)))
(define-fun let177!p () (Poly Int) (PAdd (PMul (PConst sel_15) let84!p) (PMul (PSub (PConst 1) (PConst sel_15)) let1!p)))
(define-fun let174!p () (Poly Int) (PAdd (PMul (PConst sel_16) let80!p) (PMul (PSub (PConst 1) (PConst sel_16)) let1!p)))
(define-fun let171!p () (Poly Int) (PAdd (PMul (PConst sel_17) let76!p) (PMul (PSub (PConst 1) (PConst sel_17)) let1!p)))
(define-fun let168!p () (Poly Int) (PAdd (PMul (PConst sel_18) let72!p) (PMul (PSub (PConst 1) (PConst sel_18)) let1!p)))
(define-fun let165!p () (Poly Int) (PAdd (PMul (PConst sel_19) let68!p) (PMul (PSub (PConst 1) (PConst sel_19)) let1!p)))
(define-fun let162!p () (Poly Int) (PAdd (PMul (PConst sel_20) let64!p) (PMul (PSub (PConst 1) (PConst sel_20)) let1!p)))
(define-fun let190!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let189!p let186!p) let183!p) let180!p) let177!p) let174!p) let171!p) let168!p) let165!p) let162!p))
(define-fun let159!p () (Poly Int) (PNeg let105!p))
(define-fun let191!p () (Poly Int) (PAdd let190!p let159!p))
(define-fun let156!p () (Poly Int) (PConst fresh_pf22_is_zero_inv))
(define-fun let151!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581183490))
(define-fun let153!p () (Poly Int) (PAdd let152!p let151!p))
(define-fun let157!p () (Poly Int) (PMul let156!p let153!p))
(define-fun let58!p () (Poly Int) (PConst fresh_pf23_is_zero))
(define-fun let59!p () (Poly Int) (PNeg let58!p))
(define-fun let60!p () (Poly Int) (PAdd let59!p let2!p))
(define-fun let154!p () (Poly Int) (PMul let58!p let153!p))
(define-fun let126!p () (Poly Int) (PConst fresh_pf24_cmp_bit0))
(define-fun let149!p () (Poly Int) (PMul let126!p let126!p))
(define-fun let124!p () (Poly Int) (PConst fresh_pf25_cmp_bit1))
(define-fun let147!p () (Poly Int) (PMul let124!p let124!p))
(define-fun let122!p () (Poly Int) (PConst fresh_pf26_cmp_bit2))
(define-fun let145!p () (Poly Int) (PMul let122!p let122!p))
(define-fun let120!p () (Poly Int) (PConst fresh_pf27_cmp_bit3))
(define-fun let143!p () (Poly Int) (PMul let120!p let120!p))
(define-fun let118!p () (Poly Int) (PConst fresh_pf28_cmp_bit4))
(define-fun let141!p () (Poly Int) (PMul let118!p let118!p))
(define-fun let116!p () (Poly Int) (PConst fresh_pf29_cmp_bit5))
(define-fun let139!p () (Poly Int) (PMul let116!p let116!p))
(define-fun let114!p () (Poly Int) (PConst fresh_pf30_cmp_bit6))
(define-fun let137!p () (Poly Int) (PMul let114!p let114!p))
(define-fun let112!p () (Poly Int) (PConst fresh_pf31_cmp_bit7))
(define-fun let135!p () (Poly Int) (PMul let112!p let112!p))
(define-fun let110!p () (Poly Int) (PConst fresh_pf32_cmp_bit8))
(define-fun let133!p () (Poly Int) (PMul let110!p let110!p))
(define-fun let108!p () (Poly Int) (PConst fresh_pf33_cmp_bit9))
(define-fun let131!p () (Poly Int) (PMul let108!p let108!p))
(define-fun let57!p () (Poly Int) (PConst fresh_pf34_cmp_bit10))
(define-fun let129!p () (Poly Int) (PMul let57!p let57!p))
(define-fun let125!p () (Poly Int) (PMul let124!p let96!p))
(define-fun let123!p () (Poly Int) (PMul let122!p let92!p))
(define-fun let121!p () (Poly Int) (PMul let120!p let88!p))
(define-fun let119!p () (Poly Int) (PMul let118!p let84!p))
(define-fun let117!p () (Poly Int) (PMul let116!p let80!p))
(define-fun let115!p () (Poly Int) (PMul let114!p let76!p))
(define-fun let113!p () (Poly Int) (PMul let112!p let72!p))
(define-fun let111!p () (Poly Int) (PMul let110!p let68!p))
(define-fun let109!p () (Poly Int) (PMul let108!p let64!p))
(define-fun let63!p () (Poly Int) (PConst 1024))
(define-fun let107!p () (Poly Int) (PMul let57!p let63!p))
(define-fun let127!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let126!p let125!p) let123!p) let121!p) let119!p) let117!p) let115!p) let113!p) let111!p) let109!p) let107!p))
(define-fun let104!p () (Poly Int) (PNeg let103!p))
(define-fun let106!p () (Poly Int) (PAdd (PAdd let105!p let104!p) let63!p))
(define-fun let61!p () (Poly Int) (PMul let60!p let57!p))
; native part
(assert (>= fresh_pf21_div_r_bit9 0)) ; native 0
(assert (< fresh_pf21_div_r_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf20_div_r_bit8 0)) ; native 2
(assert (< fresh_pf20_div_r_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf19_div_r_bit7 0)) ; native 4
(assert (< fresh_pf19_div_r_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf18_div_r_bit6 0)) ; native 6
(assert (< fresh_pf18_div_r_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf17_div_r_bit5 0)) ; native 8
(assert (< fresh_pf17_div_r_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf16_div_r_bit4 0)) ; native 10
(assert (< fresh_pf16_div_r_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf15_div_r_bit3 0)) ; native 12
(assert (< fresh_pf15_div_r_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf14_div_r_bit2 0)) ; native 14
(assert (< fresh_pf14_div_r_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf13_div_r_bit1 0)) ; native 16
(assert (< fresh_pf13_div_r_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf12_div_r_bit0 0)) ; native 18
(assert (< fresh_pf12_div_r_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf34_cmp_bit10 0)) ; native 20
(assert (< fresh_pf34_cmp_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf23_is_zero 0)) ; native 22
(assert (< fresh_pf23_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf1_div_r 0)) ; native 24
(assert (< fresh_pf1_div_r 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf33_cmp_bit9 0)) ; native 26
(assert (< fresh_pf33_cmp_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf32_cmp_bit8 0)) ; native 28
(assert (< fresh_pf32_cmp_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf31_cmp_bit7 0)) ; native 30
(assert (< fresh_pf31_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf30_cmp_bit6 0)) ; native 32
(assert (< fresh_pf30_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf29_cmp_bit5 0)) ; native 34
(assert (< fresh_pf29_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf28_cmp_bit4 0)) ; native 36
(assert (< fresh_pf28_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf27_cmp_bit3 0)) ; native 38
(assert (< fresh_pf27_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= fresh_pf26_cmp_bit2 0)) ; native 40
(assert (< fresh_pf26_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= fresh_pf25_cmp_bit1 0)) ; native 42
(assert (< fresh_pf25_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= fresh_pf24_cmp_bit0 0)) ; native 44
(assert (< fresh_pf24_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= fresh_pf0_div_q 0)) ; native 46
(assert (< fresh_pf0_div_q 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= fresh_pf22_is_zero_inv 0)) ; native 48
(assert (< fresh_pf22_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= fresh_pf11_div_q_bit9 0)) ; native 50
(assert (< fresh_pf11_div_q_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= fresh_pf10_div_q_bit8 0)) ; native 52
(assert (< fresh_pf10_div_q_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= fresh_pf9_div_q_bit7 0)) ; native 54
(assert (< fresh_pf9_div_q_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= fresh_pf8_div_q_bit6 0)) ; native 56
(assert (< fresh_pf8_div_q_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= fresh_pf7_div_q_bit5 0)) ; native 58
(assert (< fresh_pf7_div_q_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= fresh_pf6_div_q_bit4 0)) ; native 60
(assert (< fresh_pf6_div_q_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= fresh_pf5_div_q_bit3 0)) ; native 62
(assert (< fresh_pf5_div_q_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= fresh_pf4_div_q_bit2 0)) ; native 64
(assert (< fresh_pf4_div_q_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= fresh_pf3_div_q_bit1 0)) ; native 66
(assert (< fresh_pf3_div_q_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= fresh_pf2_div_q_bit0 0)) ; native 68
(assert (< fresh_pf2_div_q_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert let265) ; native 70
(assert let263) ; native 71
(assert let261) ; native 72
(assert let259) ; native 73
(assert let257) ; native 74
(assert let255) ; native 75
(assert let253) ; native 76
(assert let251) ; native 77
(assert let249) ; native 78
(assert let247) ; native 79
(assert let245) ; native 80
(assert let224) ; native 81
(assert let222) ; native 82
(assert let220) ; native 83
(assert let218) ; native 84
(assert let216) ; native 85
(assert let214) ; native 86
(assert let212) ; native 87
(assert let210) ; native 88
(assert let208) ; native 89
(assert let206) ; native 90
(assert let204) ; native 91
(assert let193) ; native 92
(assert let158) ; native 93
(assert let155) ; native 94
(assert let150) ; native 95
(assert let148) ; native 96
(assert let146) ; native 97
(assert let144) ; native 98
(assert let142) ; native 99
(assert let140) ; native 100
(assert let138) ; native 101
(assert let136) ; native 102
(assert let134) ; native 103
(assert let132) ; native 104
(assert let130) ; native 105
(assert let128) ; native 106
(assert let62) ; native 107
(assert (not let56)) ; native 108
; selector definitions
(assert (= sel_1 (ite let101 1 0))) ; def sel_1
(assert (= sel_2 (ite let98 1 0))) ; def sel_2
(assert (= sel_3 (ite let94 1 0))) ; def sel_3
(assert (= sel_4 (ite let90 1 0))) ; def sel_4
(assert (= sel_5 (ite let86 1 0))) ; def sel_5
(assert (= sel_6 (ite let82 1 0))) ; def sel_6
(assert (= sel_7 (ite let78 1 0))) ; def sel_7
(assert (= sel_8 (ite let74 1 0))) ; def sel_8
(assert (= sel_9 (ite let70 1 0))) ; def sel_9
(assert (= sel_10 (ite let66 1 0))) ; def sel_10
(assert (= sel_11 (ite let188 1 0))) ; def sel_11
(assert (= sel_12 (ite let185 1 0))) ; def sel_12
(assert (= sel_13 (ite let182 1 0))) ; def sel_13
(assert (= sel_14 (ite let179 1 0))) ; def sel_14
(assert (= sel_15 (ite let176 1 0))) ; def sel_15
(assert (= sel_16 (ite let173 1 0))) ; def sel_16
(assert (= sel_17 (ite let170 1 0))) ; def sel_17
(assert (= sel_18 (ite let167 1 0))) ; def sel_18
(assert (= sel_19 (ite let164 1 0))) ; def sel_19
(assert (= sel_20 (ite let161 1 0))) ; def sel_20
; algebraic part
(assert (eqmodP1 let264!p let243!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 70
(assert (eqmodP1 let262!p let241!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 71
(assert (eqmodP1 let260!p let239!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 72
(assert (eqmodP1 let258!p let237!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 73
(assert (eqmodP1 let256!p let235!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 74
(assert (eqmodP1 let254!p let233!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 75
(assert (eqmodP1 let252!p let231!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 76
(assert (eqmodP1 let250!p let229!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 77
(assert (eqmodP1 let248!p let227!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 78
(assert (eqmodP1 let246!p let225!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 79
(assert (eqmodP1 let244!p let152!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 80
(assert (eqmodP1 let223!p let51!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 81
(assert (eqmodP1 let221!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 82
(assert (eqmodP1 let219!p let41!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 83
(assert (eqmodP1 let217!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 84
(assert (eqmodP1 let215!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 85
(assert (eqmodP1 let213!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 86
(assert (eqmodP1 let211!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 87
(assert (eqmodP1 let209!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 88
(assert (eqmodP1 let207!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 89
(assert (eqmodP1 let205!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 90
(assert (eqmodP1 let203!p let105!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 91
(assert (eqmodP1 let192!p let191!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 92
(assert (eqmodP1 let157!p let60!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 93
(assert (eqmodP1 let154!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 94
(assert (eqmodP1 let149!p let126!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 95
(assert (eqmodP1 let147!p let124!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 96
(assert (eqmodP1 let145!p let122!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 97
(assert (eqmodP1 let143!p let120!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 98
(assert (eqmodP1 let141!p let118!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 99
(assert (eqmodP1 let139!p let116!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 100
(assert (eqmodP1 let137!p let114!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 101
(assert (eqmodP1 let135!p let112!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 102
(assert (eqmodP1 let133!p let110!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 103
(assert (eqmodP1 let131!p let108!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 104
(assert (eqmodP1 let129!p let57!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 105
(assert (eqmodP1 let127!p let106!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 106
(assert (eqmodP1 let61!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 107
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
(check-sat)
(exit)
