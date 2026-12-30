; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvurem_9.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 35/35/35/35 disj 0/0/0/0 neg 1/0/1/0 other 64/0/64/0; selectors 18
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
(declare-fun fresh_pf19_div_r_bit8 () Int)
(declare-fun b () (_ BitVec 9))
(declare-fun a () (_ BitVec 9))
(declare-fun fresh_pf18_div_r_bit7 () Int)
(declare-fun fresh_pf17_div_r_bit6 () Int)
(declare-fun fresh_pf16_div_r_bit5 () Int)
(declare-fun fresh_pf15_div_r_bit4 () Int)
(declare-fun fresh_pf14_div_r_bit3 () Int)
(declare-fun fresh_pf13_div_r_bit2 () Int)
(declare-fun fresh_pf12_div_r_bit1 () Int)
(declare-fun fresh_pf11_div_r_bit0 () Int)
(declare-fun fresh_pf31_cmp_bit9 () Int)
(declare-fun fresh_pf21_is_zero () Int)
(declare-fun fresh_pf1_div_r () Int)
(declare-fun fresh_pf30_cmp_bit8 () Int)
(declare-fun fresh_pf29_cmp_bit7 () Int)
(declare-fun fresh_pf28_cmp_bit6 () Int)
(declare-fun fresh_pf27_cmp_bit5 () Int)
(declare-fun fresh_pf26_cmp_bit4 () Int)
(declare-fun fresh_pf25_cmp_bit3 () Int)
(declare-fun fresh_pf24_cmp_bit2 () Int)
(declare-fun fresh_pf23_cmp_bit1 () Int)
(declare-fun fresh_pf22_cmp_bit0 () Int)
(declare-fun fresh_pf0_div_q () Int)
(declare-fun fresh_pf20_is_zero_inv () Int)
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
(define-fun let0 () Int fresh_pf19_div_r_bit8)
(define-fun let1 () Int 0)
(define-fun let2 () Int 1)
(define-fun let3 () (_ BitVec 1) #b1)
(define-fun let4 () (_ BitVec 9) b)
(define-fun let5 () (_ BitVec 9) a)
(define-fun let6 () (_ BitVec 9) (bvurem let5 let4))
(define-fun let7 () (_ BitVec 1) ((_ extract 8 8) let6))
(define-fun let8 () Bool (= let7 let3))
(define-fun let9 () Int (ite let8 let2 let1))
(define-fun let10 () Bool (= (mod (- let9 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let11 () Int fresh_pf18_div_r_bit7)
(define-fun let12 () (_ BitVec 1) ((_ extract 7 7) let6))
(define-fun let13 () Bool (= let12 let3))
(define-fun let14 () Int (ite let13 let2 let1))
(define-fun let15 () Bool (= (mod (- let14 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Int fresh_pf17_div_r_bit6)
(define-fun let17 () (_ BitVec 1) ((_ extract 6 6) let6))
(define-fun let18 () Bool (= let17 let3))
(define-fun let19 () Int (ite let18 let2 let1))
(define-fun let20 () Bool (= (mod (- let19 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int fresh_pf16_div_r_bit5)
(define-fun let22 () (_ BitVec 1) ((_ extract 5 5) let6))
(define-fun let23 () Bool (= let22 let3))
(define-fun let24 () Int (ite let23 let2 let1))
(define-fun let25 () Bool (= (mod (- let24 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Int fresh_pf15_div_r_bit4)
(define-fun let27 () (_ BitVec 1) ((_ extract 4 4) let6))
(define-fun let28 () Bool (= let27 let3))
(define-fun let29 () Int (ite let28 let2 let1))
(define-fun let30 () Bool (= (mod (- let29 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Int fresh_pf14_div_r_bit3)
(define-fun let32 () (_ BitVec 1) ((_ extract 3 3) let6))
(define-fun let33 () Bool (= let32 let3))
(define-fun let34 () Int (ite let33 let2 let1))
(define-fun let35 () Bool (= (mod (- let34 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let36 () Int fresh_pf13_div_r_bit2)
(define-fun let37 () (_ BitVec 1) ((_ extract 2 2) let6))
(define-fun let38 () Bool (= let37 let3))
(define-fun let39 () Int (ite let38 let2 let1))
(define-fun let40 () Bool (= (mod (- let39 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Int fresh_pf12_div_r_bit1)
(define-fun let42 () (_ BitVec 1) ((_ extract 1 1) let6))
(define-fun let43 () Bool (= let42 let3))
(define-fun let44 () Int (ite let43 let2 let1))
(define-fun let45 () Bool (= (mod (- let44 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Int fresh_pf11_div_r_bit0)
(define-fun let47 () (_ BitVec 1) ((_ extract 0 0) let6))
(define-fun let48 () Bool (= let47 let3))
(define-fun let49 () Int (ite let48 let2 let1))
(define-fun let50 () Bool (= (mod (- let49 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let51 () Bool (and let50 let45 let40 let35 let30 let25 let20 let15 let10))
(define-fun let52 () Int fresh_pf31_cmp_bit9)
(define-fun let53 () Int fresh_pf21_is_zero)
(define-fun let54 () Int (- let53))
(define-fun let55 () Int (+ let54 let2))
(define-fun let56 () Int (* let55 let52))
(define-fun let57 () Bool (= (mod (- let56 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let58 () Int 512)
(define-fun let59 () Int 256)
(define-fun let60 () (_ BitVec 1) ((_ extract 8 8) let4))
(define-fun let61 () Bool (= let60 let3))
(define-fun let62 () Int (ite let61 let59 let1))
(define-fun let63 () Int 128)
(define-fun let64 () (_ BitVec 1) ((_ extract 7 7) let4))
(define-fun let65 () Bool (= let64 let3))
(define-fun let66 () Int (ite let65 let63 let1))
(define-fun let67 () Int 64)
(define-fun let68 () (_ BitVec 1) ((_ extract 6 6) let4))
(define-fun let69 () Bool (= let68 let3))
(define-fun let70 () Int (ite let69 let67 let1))
(define-fun let71 () Int 32)
(define-fun let72 () (_ BitVec 1) ((_ extract 5 5) let4))
(define-fun let73 () Bool (= let72 let3))
(define-fun let74 () Int (ite let73 let71 let1))
(define-fun let75 () Int 16)
(define-fun let76 () (_ BitVec 1) ((_ extract 4 4) let4))
(define-fun let77 () Bool (= let76 let3))
(define-fun let78 () Int (ite let77 let75 let1))
(define-fun let79 () Int 8)
(define-fun let80 () (_ BitVec 1) ((_ extract 3 3) let4))
(define-fun let81 () Bool (= let80 let3))
(define-fun let82 () Int (ite let81 let79 let1))
(define-fun let83 () Int 4)
(define-fun let84 () (_ BitVec 1) ((_ extract 2 2) let4))
(define-fun let85 () Bool (= let84 let3))
(define-fun let86 () Int (ite let85 let83 let1))
(define-fun let87 () Int 2)
(define-fun let88 () (_ BitVec 1) ((_ extract 1 1) let4))
(define-fun let89 () Bool (= let88 let3))
(define-fun let90 () Int (ite let89 let87 let1))
(define-fun let91 () (_ BitVec 1) ((_ extract 0 0) let4))
(define-fun let92 () Bool (= let91 let3))
(define-fun let93 () Int (ite let92 let2 let1))
(define-fun let94 () Int (+ let93 let90 let86 let82 let78 let74 let70 let66 let62))
(define-fun let95 () Int (- let94))
(define-fun let96 () Int fresh_pf1_div_r)
(define-fun let97 () Int (+ let96 let95 let58))
(define-fun let98 () Int (* let52 let58))
(define-fun let99 () Int fresh_pf30_cmp_bit8)
(define-fun let100 () Int (* let99 let59))
(define-fun let101 () Int fresh_pf29_cmp_bit7)
(define-fun let102 () Int (* let101 let63))
(define-fun let103 () Int fresh_pf28_cmp_bit6)
(define-fun let104 () Int (* let103 let67))
(define-fun let105 () Int fresh_pf27_cmp_bit5)
(define-fun let106 () Int (* let105 let71))
(define-fun let107 () Int fresh_pf26_cmp_bit4)
(define-fun let108 () Int (* let107 let75))
(define-fun let109 () Int fresh_pf25_cmp_bit3)
(define-fun let110 () Int (* let109 let79))
(define-fun let111 () Int fresh_pf24_cmp_bit2)
(define-fun let112 () Int (* let111 let83))
(define-fun let113 () Int fresh_pf23_cmp_bit1)
(define-fun let114 () Int (* let113 let87))
(define-fun let115 () Int fresh_pf22_cmp_bit0)
(define-fun let116 () Int (+ let115 let114 let112 let110 let108 let106 let104 let102 let100 let98))
(define-fun let117 () Bool (= (mod (- let116 let97) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let118 () Int (* let52 let52))
(define-fun let119 () Bool (= (mod (- let118 let52) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let120 () Int (* let99 let99))
(define-fun let121 () Bool (= (mod (- let120 let99) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let122 () Int (* let101 let101))
(define-fun let123 () Bool (= (mod (- let122 let101) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let124 () Int (* let103 let103))
(define-fun let125 () Bool (= (mod (- let124 let103) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let126 () Int (* let105 let105))
(define-fun let127 () Bool (= (mod (- let126 let105) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let128 () Int (* let107 let107))
(define-fun let129 () Bool (= (mod (- let128 let107) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let130 () Int (* let109 let109))
(define-fun let131 () Bool (= (mod (- let130 let109) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let132 () Int (* let111 let111))
(define-fun let133 () Bool (= (mod (- let132 let111) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let134 () Int (* let113 let113))
(define-fun let135 () Bool (= (mod (- let134 let113) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let136 () Int (* let115 let115))
(define-fun let137 () Bool (= (mod (- let136 let115) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let138 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184002)
(define-fun let139 () Int fresh_pf0_div_q)
(define-fun let140 () Int (+ let139 let138))
(define-fun let141 () Int (* let53 let140))
(define-fun let142 () Bool (= (mod (- let141 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let143 () Int fresh_pf20_is_zero_inv)
(define-fun let144 () Int (* let143 let140))
(define-fun let145 () Bool (= (mod (- let144 let55) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let146 () Int (- let96))
(define-fun let147 () (_ BitVec 1) ((_ extract 8 8) let5))
(define-fun let148 () Bool (= let147 let3))
(define-fun let149 () Int (ite let148 let59 let1))
(define-fun let150 () (_ BitVec 1) ((_ extract 7 7) let5))
(define-fun let151 () Bool (= let150 let3))
(define-fun let152 () Int (ite let151 let63 let1))
(define-fun let153 () (_ BitVec 1) ((_ extract 6 6) let5))
(define-fun let154 () Bool (= let153 let3))
(define-fun let155 () Int (ite let154 let67 let1))
(define-fun let156 () (_ BitVec 1) ((_ extract 5 5) let5))
(define-fun let157 () Bool (= let156 let3))
(define-fun let158 () Int (ite let157 let71 let1))
(define-fun let159 () (_ BitVec 1) ((_ extract 4 4) let5))
(define-fun let160 () Bool (= let159 let3))
(define-fun let161 () Int (ite let160 let75 let1))
(define-fun let162 () (_ BitVec 1) ((_ extract 3 3) let5))
(define-fun let163 () Bool (= let162 let3))
(define-fun let164 () Int (ite let163 let79 let1))
(define-fun let165 () (_ BitVec 1) ((_ extract 2 2) let5))
(define-fun let166 () Bool (= let165 let3))
(define-fun let167 () Int (ite let166 let83 let1))
(define-fun let168 () (_ BitVec 1) ((_ extract 1 1) let5))
(define-fun let169 () Bool (= let168 let3))
(define-fun let170 () Int (ite let169 let87 let1))
(define-fun let171 () (_ BitVec 1) ((_ extract 0 0) let5))
(define-fun let172 () Bool (= let171 let3))
(define-fun let173 () Int (ite let172 let2 let1))
(define-fun let174 () Int (+ let173 let170 let167 let164 let161 let158 let155 let152 let149))
(define-fun let175 () Int (+ let174 let146))
(define-fun let176 () Int (* let139 let94))
(define-fun let177 () Bool (= (mod (- let176 let175) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let178 () Int (* let0 let59))
(define-fun let179 () Int (* let11 let63))
(define-fun let180 () Int (* let16 let67))
(define-fun let181 () Int (* let21 let71))
(define-fun let182 () Int (* let26 let75))
(define-fun let183 () Int (* let31 let79))
(define-fun let184 () Int (* let36 let83))
(define-fun let185 () Int (* let41 let87))
(define-fun let186 () Int (+ let46 let185 let184 let183 let182 let181 let180 let179 let178))
(define-fun let187 () Bool (= (mod (- let186 let96) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let188 () Int (* let0 let0))
(define-fun let189 () Bool (= (mod (- let188 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let190 () Int (* let11 let11))
(define-fun let191 () Bool (= (mod (- let190 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let192 () Int (* let16 let16))
(define-fun let193 () Bool (= (mod (- let192 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let194 () Int (* let21 let21))
(define-fun let195 () Bool (= (mod (- let194 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let196 () Int (* let26 let26))
(define-fun let197 () Bool (= (mod (- let196 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let198 () Int (* let31 let31))
(define-fun let199 () Bool (= (mod (- let198 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let200 () Int (* let36 let36))
(define-fun let201 () Bool (= (mod (- let200 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let202 () Int (* let41 let41))
(define-fun let203 () Bool (= (mod (- let202 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let204 () Int (* let46 let46))
(define-fun let205 () Bool (= (mod (- let204 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let206 () Int fresh_pf10_div_q_bit8)
(define-fun let207 () Int (* let206 let59))
(define-fun let208 () Int fresh_pf9_div_q_bit7)
(define-fun let209 () Int (* let208 let63))
(define-fun let210 () Int fresh_pf8_div_q_bit6)
(define-fun let211 () Int (* let210 let67))
(define-fun let212 () Int fresh_pf7_div_q_bit5)
(define-fun let213 () Int (* let212 let71))
(define-fun let214 () Int fresh_pf6_div_q_bit4)
(define-fun let215 () Int (* let214 let75))
(define-fun let216 () Int fresh_pf5_div_q_bit3)
(define-fun let217 () Int (* let216 let79))
(define-fun let218 () Int fresh_pf4_div_q_bit2)
(define-fun let219 () Int (* let218 let83))
(define-fun let220 () Int fresh_pf3_div_q_bit1)
(define-fun let221 () Int (* let220 let87))
(define-fun let222 () Int fresh_pf2_div_q_bit0)
(define-fun let223 () Int (+ let222 let221 let219 let217 let215 let213 let211 let209 let207))
(define-fun let224 () Bool (= (mod (- let223 let139) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let225 () Int (* let206 let206))
(define-fun let226 () Bool (= (mod (- let225 let206) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let227 () Int (* let208 let208))
(define-fun let228 () Bool (= (mod (- let227 let208) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let229 () Int (* let210 let210))
(define-fun let230 () Bool (= (mod (- let229 let210) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let231 () Int (* let212 let212))
(define-fun let232 () Bool (= (mod (- let231 let212) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let233 () Int (* let214 let214))
(define-fun let234 () Bool (= (mod (- let233 let214) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let235 () Int (* let216 let216))
(define-fun let236 () Bool (= (mod (- let235 let216) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let237 () Int (* let218 let218))
(define-fun let238 () Bool (= (mod (- let237 let218) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let239 () Int (* let220 let220))
(define-fun let240 () Bool (= (mod (- let239 let220) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let241 () Int (* let222 let222))
(define-fun let242 () Bool (= (mod (- let241 let222) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let243 () Bool (and let242 let240 let238 let236 let234 let232 let230 let228 let226 let224 let205 let203 let201 let199 let197 let195 let193 let191 let189 let187 let177 let145 let142 let137 let135 let133 let131 let129 let127 let125 let123 let121 let119 let117 let57))
(define-fun let244 () Bool (=> let243 let51))
(define-fun let245 () Bool (not let244))
(define-fun let222!p () (Poly Int) (PConst fresh_pf2_div_q_bit0))
(define-fun let241!p () (Poly Int) (PMul let222!p let222!p))
(define-fun let220!p () (Poly Int) (PConst fresh_pf3_div_q_bit1))
(define-fun let239!p () (Poly Int) (PMul let220!p let220!p))
(define-fun let218!p () (Poly Int) (PConst fresh_pf4_div_q_bit2))
(define-fun let237!p () (Poly Int) (PMul let218!p let218!p))
(define-fun let216!p () (Poly Int) (PConst fresh_pf5_div_q_bit3))
(define-fun let235!p () (Poly Int) (PMul let216!p let216!p))
(define-fun let214!p () (Poly Int) (PConst fresh_pf6_div_q_bit4))
(define-fun let233!p () (Poly Int) (PMul let214!p let214!p))
(define-fun let212!p () (Poly Int) (PConst fresh_pf7_div_q_bit5))
(define-fun let231!p () (Poly Int) (PMul let212!p let212!p))
(define-fun let210!p () (Poly Int) (PConst fresh_pf8_div_q_bit6))
(define-fun let229!p () (Poly Int) (PMul let210!p let210!p))
(define-fun let208!p () (Poly Int) (PConst fresh_pf9_div_q_bit7))
(define-fun let227!p () (Poly Int) (PMul let208!p let208!p))
(define-fun let206!p () (Poly Int) (PConst fresh_pf10_div_q_bit8))
(define-fun let225!p () (Poly Int) (PMul let206!p let206!p))
(define-fun let87!p () (Poly Int) (PConst 2))
(define-fun let221!p () (Poly Int) (PMul let220!p let87!p))
(define-fun let83!p () (Poly Int) (PConst 4))
(define-fun let219!p () (Poly Int) (PMul let218!p let83!p))
(define-fun let79!p () (Poly Int) (PConst 8))
(define-fun let217!p () (Poly Int) (PMul let216!p let79!p))
(define-fun let75!p () (Poly Int) (PConst 16))
(define-fun let215!p () (Poly Int) (PMul let214!p let75!p))
(define-fun let71!p () (Poly Int) (PConst 32))
(define-fun let213!p () (Poly Int) (PMul let212!p let71!p))
(define-fun let67!p () (Poly Int) (PConst 64))
(define-fun let211!p () (Poly Int) (PMul let210!p let67!p))
(define-fun let63!p () (Poly Int) (PConst 128))
(define-fun let209!p () (Poly Int) (PMul let208!p let63!p))
(define-fun let59!p () (Poly Int) (PConst 256))
(define-fun let207!p () (Poly Int) (PMul let206!p let59!p))
(define-fun let223!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let222!p let221!p) let219!p) let217!p) let215!p) let213!p) let211!p) let209!p) let207!p))
(define-fun let139!p () (Poly Int) (PConst fresh_pf0_div_q))
(define-fun let46!p () (Poly Int) (PConst fresh_pf11_div_r_bit0))
(define-fun let204!p () (Poly Int) (PMul let46!p let46!p))
(define-fun let41!p () (Poly Int) (PConst fresh_pf12_div_r_bit1))
(define-fun let202!p () (Poly Int) (PMul let41!p let41!p))
(define-fun let36!p () (Poly Int) (PConst fresh_pf13_div_r_bit2))
(define-fun let200!p () (Poly Int) (PMul let36!p let36!p))
(define-fun let31!p () (Poly Int) (PConst fresh_pf14_div_r_bit3))
(define-fun let198!p () (Poly Int) (PMul let31!p let31!p))
(define-fun let26!p () (Poly Int) (PConst fresh_pf15_div_r_bit4))
(define-fun let196!p () (Poly Int) (PMul let26!p let26!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf16_div_r_bit5))
(define-fun let194!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf17_div_r_bit6))
(define-fun let192!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let11!p () (Poly Int) (PConst fresh_pf18_div_r_bit7))
(define-fun let190!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf19_div_r_bit8))
(define-fun let188!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let185!p () (Poly Int) (PMul let41!p let87!p))
(define-fun let184!p () (Poly Int) (PMul let36!p let83!p))
(define-fun let183!p () (Poly Int) (PMul let31!p let79!p))
(define-fun let182!p () (Poly Int) (PMul let26!p let75!p))
(define-fun let181!p () (Poly Int) (PMul let21!p let71!p))
(define-fun let180!p () (Poly Int) (PMul let16!p let67!p))
(define-fun let179!p () (Poly Int) (PMul let11!p let63!p))
(define-fun let178!p () (Poly Int) (PMul let0!p let59!p))
(define-fun let186!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let46!p let185!p) let184!p) let183!p) let182!p) let181!p) let180!p) let179!p) let178!p))
(define-fun let96!p () (Poly Int) (PConst fresh_pf1_div_r))
(define-fun let2!p () (Poly Int) (PConst 1))
(define-fun let1!p () (Poly Int) (PConst 0))
(define-fun let93!p () (Poly Int) (PAdd (PMul (PConst sel_1) let2!p) (PMul (PSub (PConst 1) (PConst sel_1)) let1!p)))
(define-fun let90!p () (Poly Int) (PAdd (PMul (PConst sel_2) let87!p) (PMul (PSub (PConst 1) (PConst sel_2)) let1!p)))
(define-fun let86!p () (Poly Int) (PAdd (PMul (PConst sel_3) let83!p) (PMul (PSub (PConst 1) (PConst sel_3)) let1!p)))
(define-fun let82!p () (Poly Int) (PAdd (PMul (PConst sel_4) let79!p) (PMul (PSub (PConst 1) (PConst sel_4)) let1!p)))
(define-fun let78!p () (Poly Int) (PAdd (PMul (PConst sel_5) let75!p) (PMul (PSub (PConst 1) (PConst sel_5)) let1!p)))
(define-fun let74!p () (Poly Int) (PAdd (PMul (PConst sel_6) let71!p) (PMul (PSub (PConst 1) (PConst sel_6)) let1!p)))
(define-fun let70!p () (Poly Int) (PAdd (PMul (PConst sel_7) let67!p) (PMul (PSub (PConst 1) (PConst sel_7)) let1!p)))
(define-fun let66!p () (Poly Int) (PAdd (PMul (PConst sel_8) let63!p) (PMul (PSub (PConst 1) (PConst sel_8)) let1!p)))
(define-fun let62!p () (Poly Int) (PAdd (PMul (PConst sel_9) let59!p) (PMul (PSub (PConst 1) (PConst sel_9)) let1!p)))
(define-fun let94!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let93!p let90!p) let86!p) let82!p) let78!p) let74!p) let70!p) let66!p) let62!p))
(define-fun let176!p () (Poly Int) (PMul let139!p let94!p))
(define-fun let173!p () (Poly Int) (PAdd (PMul (PConst sel_10) let2!p) (PMul (PSub (PConst 1) (PConst sel_10)) let1!p)))
(define-fun let170!p () (Poly Int) (PAdd (PMul (PConst sel_11) let87!p) (PMul (PSub (PConst 1) (PConst sel_11)) let1!p)))
(define-fun let167!p () (Poly Int) (PAdd (PMul (PConst sel_12) let83!p) (PMul (PSub (PConst 1) (PConst sel_12)) let1!p)))
(define-fun let164!p () (Poly Int) (PAdd (PMul (PConst sel_13) let79!p) (PMul (PSub (PConst 1) (PConst sel_13)) let1!p)))
(define-fun let161!p () (Poly Int) (PAdd (PMul (PConst sel_14) let75!p) (PMul (PSub (PConst 1) (PConst sel_14)) let1!p)))
(define-fun let158!p () (Poly Int) (PAdd (PMul (PConst sel_15) let71!p) (PMul (PSub (PConst 1) (PConst sel_15)) let1!p)))
(define-fun let155!p () (Poly Int) (PAdd (PMul (PConst sel_16) let67!p) (PMul (PSub (PConst 1) (PConst sel_16)) let1!p)))
(define-fun let152!p () (Poly Int) (PAdd (PMul (PConst sel_17) let63!p) (PMul (PSub (PConst 1) (PConst sel_17)) let1!p)))
(define-fun let149!p () (Poly Int) (PAdd (PMul (PConst sel_18) let59!p) (PMul (PSub (PConst 1) (PConst sel_18)) let1!p)))
(define-fun let174!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let173!p let170!p) let167!p) let164!p) let161!p) let158!p) let155!p) let152!p) let149!p))
(define-fun let146!p () (Poly Int) (PNeg let96!p))
(define-fun let175!p () (Poly Int) (PAdd let174!p let146!p))
(define-fun let143!p () (Poly Int) (PConst fresh_pf20_is_zero_inv))
(define-fun let138!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184002))
(define-fun let140!p () (Poly Int) (PAdd let139!p let138!p))
(define-fun let144!p () (Poly Int) (PMul let143!p let140!p))
(define-fun let53!p () (Poly Int) (PConst fresh_pf21_is_zero))
(define-fun let54!p () (Poly Int) (PNeg let53!p))
(define-fun let55!p () (Poly Int) (PAdd let54!p let2!p))
(define-fun let141!p () (Poly Int) (PMul let53!p let140!p))
(define-fun let115!p () (Poly Int) (PConst fresh_pf22_cmp_bit0))
(define-fun let136!p () (Poly Int) (PMul let115!p let115!p))
(define-fun let113!p () (Poly Int) (PConst fresh_pf23_cmp_bit1))
(define-fun let134!p () (Poly Int) (PMul let113!p let113!p))
(define-fun let111!p () (Poly Int) (PConst fresh_pf24_cmp_bit2))
(define-fun let132!p () (Poly Int) (PMul let111!p let111!p))
(define-fun let109!p () (Poly Int) (PConst fresh_pf25_cmp_bit3))
(define-fun let130!p () (Poly Int) (PMul let109!p let109!p))
(define-fun let107!p () (Poly Int) (PConst fresh_pf26_cmp_bit4))
(define-fun let128!p () (Poly Int) (PMul let107!p let107!p))
(define-fun let105!p () (Poly Int) (PConst fresh_pf27_cmp_bit5))
(define-fun let126!p () (Poly Int) (PMul let105!p let105!p))
(define-fun let103!p () (Poly Int) (PConst fresh_pf28_cmp_bit6))
(define-fun let124!p () (Poly Int) (PMul let103!p let103!p))
(define-fun let101!p () (Poly Int) (PConst fresh_pf29_cmp_bit7))
(define-fun let122!p () (Poly Int) (PMul let101!p let101!p))
(define-fun let99!p () (Poly Int) (PConst fresh_pf30_cmp_bit8))
(define-fun let120!p () (Poly Int) (PMul let99!p let99!p))
(define-fun let52!p () (Poly Int) (PConst fresh_pf31_cmp_bit9))
(define-fun let118!p () (Poly Int) (PMul let52!p let52!p))
(define-fun let114!p () (Poly Int) (PMul let113!p let87!p))
(define-fun let112!p () (Poly Int) (PMul let111!p let83!p))
(define-fun let110!p () (Poly Int) (PMul let109!p let79!p))
(define-fun let108!p () (Poly Int) (PMul let107!p let75!p))
(define-fun let106!p () (Poly Int) (PMul let105!p let71!p))
(define-fun let104!p () (Poly Int) (PMul let103!p let67!p))
(define-fun let102!p () (Poly Int) (PMul let101!p let63!p))
(define-fun let100!p () (Poly Int) (PMul let99!p let59!p))
(define-fun let58!p () (Poly Int) (PConst 512))
(define-fun let98!p () (Poly Int) (PMul let52!p let58!p))
(define-fun let116!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let115!p let114!p) let112!p) let110!p) let108!p) let106!p) let104!p) let102!p) let100!p) let98!p))
(define-fun let95!p () (Poly Int) (PNeg let94!p))
(define-fun let97!p () (Poly Int) (PAdd (PAdd let96!p let95!p) let58!p))
(define-fun let56!p () (Poly Int) (PMul let55!p let52!p))
; native part
(assert (>= fresh_pf19_div_r_bit8 0)) ; native 0
(assert (< fresh_pf19_div_r_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf18_div_r_bit7 0)) ; native 2
(assert (< fresh_pf18_div_r_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf17_div_r_bit6 0)) ; native 4
(assert (< fresh_pf17_div_r_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf16_div_r_bit5 0)) ; native 6
(assert (< fresh_pf16_div_r_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf15_div_r_bit4 0)) ; native 8
(assert (< fresh_pf15_div_r_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf14_div_r_bit3 0)) ; native 10
(assert (< fresh_pf14_div_r_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf13_div_r_bit2 0)) ; native 12
(assert (< fresh_pf13_div_r_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf12_div_r_bit1 0)) ; native 14
(assert (< fresh_pf12_div_r_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf11_div_r_bit0 0)) ; native 16
(assert (< fresh_pf11_div_r_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf31_cmp_bit9 0)) ; native 18
(assert (< fresh_pf31_cmp_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf21_is_zero 0)) ; native 20
(assert (< fresh_pf21_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf1_div_r 0)) ; native 22
(assert (< fresh_pf1_div_r 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf30_cmp_bit8 0)) ; native 24
(assert (< fresh_pf30_cmp_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf29_cmp_bit7 0)) ; native 26
(assert (< fresh_pf29_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf28_cmp_bit6 0)) ; native 28
(assert (< fresh_pf28_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf27_cmp_bit5 0)) ; native 30
(assert (< fresh_pf27_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf26_cmp_bit4 0)) ; native 32
(assert (< fresh_pf26_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf25_cmp_bit3 0)) ; native 34
(assert (< fresh_pf25_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf24_cmp_bit2 0)) ; native 36
(assert (< fresh_pf24_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf23_cmp_bit1 0)) ; native 38
(assert (< fresh_pf23_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= fresh_pf22_cmp_bit0 0)) ; native 40
(assert (< fresh_pf22_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= fresh_pf0_div_q 0)) ; native 42
(assert (< fresh_pf0_div_q 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= fresh_pf20_is_zero_inv 0)) ; native 44
(assert (< fresh_pf20_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= fresh_pf10_div_q_bit8 0)) ; native 46
(assert (< fresh_pf10_div_q_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= fresh_pf9_div_q_bit7 0)) ; native 48
(assert (< fresh_pf9_div_q_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= fresh_pf8_div_q_bit6 0)) ; native 50
(assert (< fresh_pf8_div_q_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= fresh_pf7_div_q_bit5 0)) ; native 52
(assert (< fresh_pf7_div_q_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= fresh_pf6_div_q_bit4 0)) ; native 54
(assert (< fresh_pf6_div_q_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= fresh_pf5_div_q_bit3 0)) ; native 56
(assert (< fresh_pf5_div_q_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= fresh_pf4_div_q_bit2 0)) ; native 58
(assert (< fresh_pf4_div_q_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= fresh_pf3_div_q_bit1 0)) ; native 60
(assert (< fresh_pf3_div_q_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= fresh_pf2_div_q_bit0 0)) ; native 62
(assert (< fresh_pf2_div_q_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert let242) ; native 64
(assert let240) ; native 65
(assert let238) ; native 66
(assert let236) ; native 67
(assert let234) ; native 68
(assert let232) ; native 69
(assert let230) ; native 70
(assert let228) ; native 71
(assert let226) ; native 72
(assert let224) ; native 73
(assert let205) ; native 74
(assert let203) ; native 75
(assert let201) ; native 76
(assert let199) ; native 77
(assert let197) ; native 78
(assert let195) ; native 79
(assert let193) ; native 80
(assert let191) ; native 81
(assert let189) ; native 82
(assert let187) ; native 83
(assert let177) ; native 84
(assert let145) ; native 85
(assert let142) ; native 86
(assert let137) ; native 87
(assert let135) ; native 88
(assert let133) ; native 89
(assert let131) ; native 90
(assert let129) ; native 91
(assert let127) ; native 92
(assert let125) ; native 93
(assert let123) ; native 94
(assert let121) ; native 95
(assert let119) ; native 96
(assert let117) ; native 97
(assert let57) ; native 98
(assert (not let51)) ; native 99
; selector definitions
(assert (= sel_1 (ite let92 1 0))) ; def sel_1
(assert (= sel_2 (ite let89 1 0))) ; def sel_2
(assert (= sel_3 (ite let85 1 0))) ; def sel_3
(assert (= sel_4 (ite let81 1 0))) ; def sel_4
(assert (= sel_5 (ite let77 1 0))) ; def sel_5
(assert (= sel_6 (ite let73 1 0))) ; def sel_6
(assert (= sel_7 (ite let69 1 0))) ; def sel_7
(assert (= sel_8 (ite let65 1 0))) ; def sel_8
(assert (= sel_9 (ite let61 1 0))) ; def sel_9
(assert (= sel_10 (ite let172 1 0))) ; def sel_10
(assert (= sel_11 (ite let169 1 0))) ; def sel_11
(assert (= sel_12 (ite let166 1 0))) ; def sel_12
(assert (= sel_13 (ite let163 1 0))) ; def sel_13
(assert (= sel_14 (ite let160 1 0))) ; def sel_14
(assert (= sel_15 (ite let157 1 0))) ; def sel_15
(assert (= sel_16 (ite let154 1 0))) ; def sel_16
(assert (= sel_17 (ite let151 1 0))) ; def sel_17
(assert (= sel_18 (ite let148 1 0))) ; def sel_18
; algebraic part
(assert (eqmodP1 let241!p let222!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 64
(assert (eqmodP1 let239!p let220!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 65
(assert (eqmodP1 let237!p let218!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 66
(assert (eqmodP1 let235!p let216!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 67
(assert (eqmodP1 let233!p let214!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 68
(assert (eqmodP1 let231!p let212!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 69
(assert (eqmodP1 let229!p let210!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 70
(assert (eqmodP1 let227!p let208!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 71
(assert (eqmodP1 let225!p let206!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 72
(assert (eqmodP1 let223!p let139!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 73
(assert (eqmodP1 let204!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 74
(assert (eqmodP1 let202!p let41!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 75
(assert (eqmodP1 let200!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 76
(assert (eqmodP1 let198!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 77
(assert (eqmodP1 let196!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 78
(assert (eqmodP1 let194!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 79
(assert (eqmodP1 let192!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 80
(assert (eqmodP1 let190!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 81
(assert (eqmodP1 let188!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 82
(assert (eqmodP1 let186!p let96!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 83
(assert (eqmodP1 let176!p let175!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 84
(assert (eqmodP1 let144!p let55!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 85
(assert (eqmodP1 let141!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 86
(assert (eqmodP1 let136!p let115!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 87
(assert (eqmodP1 let134!p let113!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 88
(assert (eqmodP1 let132!p let111!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 89
(assert (eqmodP1 let130!p let109!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 90
(assert (eqmodP1 let128!p let107!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 91
(assert (eqmodP1 let126!p let105!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 92
(assert (eqmodP1 let124!p let103!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 93
(assert (eqmodP1 let122!p let101!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 94
(assert (eqmodP1 let120!p let99!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 95
(assert (eqmodP1 let118!p let52!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 96
(assert (eqmodP1 let116!p let97!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 97
(assert (eqmodP1 let56!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 98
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
(check-sat)
(exit)
