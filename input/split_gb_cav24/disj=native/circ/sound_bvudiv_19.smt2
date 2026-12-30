; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvudiv_19.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 65/65/65/65 disj 0/0/0/0 neg 1/0/1/0 other 124/0/124/0; selectors 38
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
(declare-fun fresh_pf20_div_q_bit18 () Int)
(declare-fun b () (_ BitVec 19))
(declare-fun a () (_ BitVec 19))
(declare-fun fresh_pf19_div_q_bit17 () Int)
(declare-fun fresh_pf18_div_q_bit16 () Int)
(declare-fun fresh_pf17_div_q_bit15 () Int)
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
(declare-fun fresh_pf61_cmp_bit19 () Int)
(declare-fun fresh_pf41_is_zero () Int)
(declare-fun fresh_pf1_div_r () Int)
(declare-fun fresh_pf60_cmp_bit18 () Int)
(declare-fun fresh_pf59_cmp_bit17 () Int)
(declare-fun fresh_pf58_cmp_bit16 () Int)
(declare-fun fresh_pf57_cmp_bit15 () Int)
(declare-fun fresh_pf56_cmp_bit14 () Int)
(declare-fun fresh_pf55_cmp_bit13 () Int)
(declare-fun fresh_pf54_cmp_bit12 () Int)
(declare-fun fresh_pf53_cmp_bit11 () Int)
(declare-fun fresh_pf52_cmp_bit10 () Int)
(declare-fun fresh_pf51_cmp_bit9 () Int)
(declare-fun fresh_pf50_cmp_bit8 () Int)
(declare-fun fresh_pf49_cmp_bit7 () Int)
(declare-fun fresh_pf48_cmp_bit6 () Int)
(declare-fun fresh_pf47_cmp_bit5 () Int)
(declare-fun fresh_pf46_cmp_bit4 () Int)
(declare-fun fresh_pf45_cmp_bit3 () Int)
(declare-fun fresh_pf44_cmp_bit2 () Int)
(declare-fun fresh_pf43_cmp_bit1 () Int)
(declare-fun fresh_pf42_cmp_bit0 () Int)
(declare-fun fresh_pf0_div_q () Int)
(declare-fun fresh_pf40_is_zero_inv () Int)
(declare-fun fresh_pf39_div_r_bit18 () Int)
(declare-fun fresh_pf38_div_r_bit17 () Int)
(declare-fun fresh_pf37_div_r_bit16 () Int)
(declare-fun fresh_pf36_div_r_bit15 () Int)
(declare-fun fresh_pf35_div_r_bit14 () Int)
(declare-fun fresh_pf34_div_r_bit13 () Int)
(declare-fun fresh_pf33_div_r_bit12 () Int)
(declare-fun fresh_pf32_div_r_bit11 () Int)
(declare-fun fresh_pf31_div_r_bit10 () Int)
(declare-fun fresh_pf30_div_r_bit9 () Int)
(declare-fun fresh_pf29_div_r_bit8 () Int)
(declare-fun fresh_pf28_div_r_bit7 () Int)
(declare-fun fresh_pf27_div_r_bit6 () Int)
(declare-fun fresh_pf26_div_r_bit5 () Int)
(declare-fun fresh_pf25_div_r_bit4 () Int)
(declare-fun fresh_pf24_div_r_bit3 () Int)
(declare-fun fresh_pf23_div_r_bit2 () Int)
(declare-fun fresh_pf22_div_r_bit1 () Int)
(declare-fun fresh_pf21_div_r_bit0 () Int)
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
(define-fun let0 () Int fresh_pf20_div_q_bit18)
(define-fun let1 () Int 0)
(define-fun let2 () Int 1)
(define-fun let3 () (_ BitVec 1) #b1)
(define-fun let4 () (_ BitVec 19) b)
(define-fun let5 () (_ BitVec 19) a)
(define-fun let6 () (_ BitVec 19) (bvudiv let5 let4))
(define-fun let7 () (_ BitVec 1) ((_ extract 18 18) let6))
(define-fun let8 () Bool (= let7 let3))
(define-fun let9 () Int (ite let8 let2 let1))
(define-fun let10 () Bool (= (mod (- let9 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let11 () Int fresh_pf19_div_q_bit17)
(define-fun let12 () (_ BitVec 1) ((_ extract 17 17) let6))
(define-fun let13 () Bool (= let12 let3))
(define-fun let14 () Int (ite let13 let2 let1))
(define-fun let15 () Bool (= (mod (- let14 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Int fresh_pf18_div_q_bit16)
(define-fun let17 () (_ BitVec 1) ((_ extract 16 16) let6))
(define-fun let18 () Bool (= let17 let3))
(define-fun let19 () Int (ite let18 let2 let1))
(define-fun let20 () Bool (= (mod (- let19 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int fresh_pf17_div_q_bit15)
(define-fun let22 () (_ BitVec 1) ((_ extract 15 15) let6))
(define-fun let23 () Bool (= let22 let3))
(define-fun let24 () Int (ite let23 let2 let1))
(define-fun let25 () Bool (= (mod (- let24 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Int fresh_pf16_div_q_bit14)
(define-fun let27 () (_ BitVec 1) ((_ extract 14 14) let6))
(define-fun let28 () Bool (= let27 let3))
(define-fun let29 () Int (ite let28 let2 let1))
(define-fun let30 () Bool (= (mod (- let29 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Int fresh_pf15_div_q_bit13)
(define-fun let32 () (_ BitVec 1) ((_ extract 13 13) let6))
(define-fun let33 () Bool (= let32 let3))
(define-fun let34 () Int (ite let33 let2 let1))
(define-fun let35 () Bool (= (mod (- let34 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let36 () Int fresh_pf14_div_q_bit12)
(define-fun let37 () (_ BitVec 1) ((_ extract 12 12) let6))
(define-fun let38 () Bool (= let37 let3))
(define-fun let39 () Int (ite let38 let2 let1))
(define-fun let40 () Bool (= (mod (- let39 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Int fresh_pf13_div_q_bit11)
(define-fun let42 () (_ BitVec 1) ((_ extract 11 11) let6))
(define-fun let43 () Bool (= let42 let3))
(define-fun let44 () Int (ite let43 let2 let1))
(define-fun let45 () Bool (= (mod (- let44 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Int fresh_pf12_div_q_bit10)
(define-fun let47 () (_ BitVec 1) ((_ extract 10 10) let6))
(define-fun let48 () Bool (= let47 let3))
(define-fun let49 () Int (ite let48 let2 let1))
(define-fun let50 () Bool (= (mod (- let49 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let51 () Int fresh_pf11_div_q_bit9)
(define-fun let52 () (_ BitVec 1) ((_ extract 9 9) let6))
(define-fun let53 () Bool (= let52 let3))
(define-fun let54 () Int (ite let53 let2 let1))
(define-fun let55 () Bool (= (mod (- let54 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let56 () Int fresh_pf10_div_q_bit8)
(define-fun let57 () (_ BitVec 1) ((_ extract 8 8) let6))
(define-fun let58 () Bool (= let57 let3))
(define-fun let59 () Int (ite let58 let2 let1))
(define-fun let60 () Bool (= (mod (- let59 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let61 () Int fresh_pf9_div_q_bit7)
(define-fun let62 () (_ BitVec 1) ((_ extract 7 7) let6))
(define-fun let63 () Bool (= let62 let3))
(define-fun let64 () Int (ite let63 let2 let1))
(define-fun let65 () Bool (= (mod (- let64 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let66 () Int fresh_pf8_div_q_bit6)
(define-fun let67 () (_ BitVec 1) ((_ extract 6 6) let6))
(define-fun let68 () Bool (= let67 let3))
(define-fun let69 () Int (ite let68 let2 let1))
(define-fun let70 () Bool (= (mod (- let69 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let71 () Int fresh_pf7_div_q_bit5)
(define-fun let72 () (_ BitVec 1) ((_ extract 5 5) let6))
(define-fun let73 () Bool (= let72 let3))
(define-fun let74 () Int (ite let73 let2 let1))
(define-fun let75 () Bool (= (mod (- let74 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let76 () Int fresh_pf6_div_q_bit4)
(define-fun let77 () (_ BitVec 1) ((_ extract 4 4) let6))
(define-fun let78 () Bool (= let77 let3))
(define-fun let79 () Int (ite let78 let2 let1))
(define-fun let80 () Bool (= (mod (- let79 let76) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let81 () Int fresh_pf5_div_q_bit3)
(define-fun let82 () (_ BitVec 1) ((_ extract 3 3) let6))
(define-fun let83 () Bool (= let82 let3))
(define-fun let84 () Int (ite let83 let2 let1))
(define-fun let85 () Bool (= (mod (- let84 let81) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let86 () Int fresh_pf4_div_q_bit2)
(define-fun let87 () (_ BitVec 1) ((_ extract 2 2) let6))
(define-fun let88 () Bool (= let87 let3))
(define-fun let89 () Int (ite let88 let2 let1))
(define-fun let90 () Bool (= (mod (- let89 let86) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let91 () Int fresh_pf3_div_q_bit1)
(define-fun let92 () (_ BitVec 1) ((_ extract 1 1) let6))
(define-fun let93 () Bool (= let92 let3))
(define-fun let94 () Int (ite let93 let2 let1))
(define-fun let95 () Bool (= (mod (- let94 let91) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let96 () Int fresh_pf2_div_q_bit0)
(define-fun let97 () (_ BitVec 1) ((_ extract 0 0) let6))
(define-fun let98 () Bool (= let97 let3))
(define-fun let99 () Int (ite let98 let2 let1))
(define-fun let100 () Bool (= (mod (- let99 let96) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let101 () Bool (and let100 let95 let90 let85 let80 let75 let70 let65 let60 let55 let50 let45 let40 let35 let30 let25 let20 let15 let10))
(define-fun let102 () Int fresh_pf61_cmp_bit19)
(define-fun let103 () Int fresh_pf41_is_zero)
(define-fun let104 () Int (- let103))
(define-fun let105 () Int (+ let104 let2))
(define-fun let106 () Int (* let105 let102))
(define-fun let107 () Bool (= (mod (- let106 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let108 () Int 524288)
(define-fun let109 () Int 262144)
(define-fun let110 () (_ BitVec 1) ((_ extract 18 18) let4))
(define-fun let111 () Bool (= let110 let3))
(define-fun let112 () Int (ite let111 let109 let1))
(define-fun let113 () Int 131072)
(define-fun let114 () (_ BitVec 1) ((_ extract 17 17) let4))
(define-fun let115 () Bool (= let114 let3))
(define-fun let116 () Int (ite let115 let113 let1))
(define-fun let117 () Int 65536)
(define-fun let118 () (_ BitVec 1) ((_ extract 16 16) let4))
(define-fun let119 () Bool (= let118 let3))
(define-fun let120 () Int (ite let119 let117 let1))
(define-fun let121 () Int 32768)
(define-fun let122 () (_ BitVec 1) ((_ extract 15 15) let4))
(define-fun let123 () Bool (= let122 let3))
(define-fun let124 () Int (ite let123 let121 let1))
(define-fun let125 () Int 16384)
(define-fun let126 () (_ BitVec 1) ((_ extract 14 14) let4))
(define-fun let127 () Bool (= let126 let3))
(define-fun let128 () Int (ite let127 let125 let1))
(define-fun let129 () Int 8192)
(define-fun let130 () (_ BitVec 1) ((_ extract 13 13) let4))
(define-fun let131 () Bool (= let130 let3))
(define-fun let132 () Int (ite let131 let129 let1))
(define-fun let133 () Int 4096)
(define-fun let134 () (_ BitVec 1) ((_ extract 12 12) let4))
(define-fun let135 () Bool (= let134 let3))
(define-fun let136 () Int (ite let135 let133 let1))
(define-fun let137 () Int 2048)
(define-fun let138 () (_ BitVec 1) ((_ extract 11 11) let4))
(define-fun let139 () Bool (= let138 let3))
(define-fun let140 () Int (ite let139 let137 let1))
(define-fun let141 () Int 1024)
(define-fun let142 () (_ BitVec 1) ((_ extract 10 10) let4))
(define-fun let143 () Bool (= let142 let3))
(define-fun let144 () Int (ite let143 let141 let1))
(define-fun let145 () Int 512)
(define-fun let146 () (_ BitVec 1) ((_ extract 9 9) let4))
(define-fun let147 () Bool (= let146 let3))
(define-fun let148 () Int (ite let147 let145 let1))
(define-fun let149 () Int 256)
(define-fun let150 () (_ BitVec 1) ((_ extract 8 8) let4))
(define-fun let151 () Bool (= let150 let3))
(define-fun let152 () Int (ite let151 let149 let1))
(define-fun let153 () Int 128)
(define-fun let154 () (_ BitVec 1) ((_ extract 7 7) let4))
(define-fun let155 () Bool (= let154 let3))
(define-fun let156 () Int (ite let155 let153 let1))
(define-fun let157 () Int 64)
(define-fun let158 () (_ BitVec 1) ((_ extract 6 6) let4))
(define-fun let159 () Bool (= let158 let3))
(define-fun let160 () Int (ite let159 let157 let1))
(define-fun let161 () Int 32)
(define-fun let162 () (_ BitVec 1) ((_ extract 5 5) let4))
(define-fun let163 () Bool (= let162 let3))
(define-fun let164 () Int (ite let163 let161 let1))
(define-fun let165 () Int 16)
(define-fun let166 () (_ BitVec 1) ((_ extract 4 4) let4))
(define-fun let167 () Bool (= let166 let3))
(define-fun let168 () Int (ite let167 let165 let1))
(define-fun let169 () Int 8)
(define-fun let170 () (_ BitVec 1) ((_ extract 3 3) let4))
(define-fun let171 () Bool (= let170 let3))
(define-fun let172 () Int (ite let171 let169 let1))
(define-fun let173 () Int 4)
(define-fun let174 () (_ BitVec 1) ((_ extract 2 2) let4))
(define-fun let175 () Bool (= let174 let3))
(define-fun let176 () Int (ite let175 let173 let1))
(define-fun let177 () Int 2)
(define-fun let178 () (_ BitVec 1) ((_ extract 1 1) let4))
(define-fun let179 () Bool (= let178 let3))
(define-fun let180 () Int (ite let179 let177 let1))
(define-fun let181 () (_ BitVec 1) ((_ extract 0 0) let4))
(define-fun let182 () Bool (= let181 let3))
(define-fun let183 () Int (ite let182 let2 let1))
(define-fun let184 () Int (+ let183 let180 let176 let172 let168 let164 let160 let156 let152 let148 let144 let140 let136 let132 let128 let124 let120 let116 let112))
(define-fun let185 () Int (- let184))
(define-fun let186 () Int fresh_pf1_div_r)
(define-fun let187 () Int (+ let186 let185 let108))
(define-fun let188 () Int (* let102 let108))
(define-fun let189 () Int fresh_pf60_cmp_bit18)
(define-fun let190 () Int (* let189 let109))
(define-fun let191 () Int fresh_pf59_cmp_bit17)
(define-fun let192 () Int (* let191 let113))
(define-fun let193 () Int fresh_pf58_cmp_bit16)
(define-fun let194 () Int (* let193 let117))
(define-fun let195 () Int fresh_pf57_cmp_bit15)
(define-fun let196 () Int (* let195 let121))
(define-fun let197 () Int fresh_pf56_cmp_bit14)
(define-fun let198 () Int (* let197 let125))
(define-fun let199 () Int fresh_pf55_cmp_bit13)
(define-fun let200 () Int (* let199 let129))
(define-fun let201 () Int fresh_pf54_cmp_bit12)
(define-fun let202 () Int (* let201 let133))
(define-fun let203 () Int fresh_pf53_cmp_bit11)
(define-fun let204 () Int (* let203 let137))
(define-fun let205 () Int fresh_pf52_cmp_bit10)
(define-fun let206 () Int (* let205 let141))
(define-fun let207 () Int fresh_pf51_cmp_bit9)
(define-fun let208 () Int (* let207 let145))
(define-fun let209 () Int fresh_pf50_cmp_bit8)
(define-fun let210 () Int (* let209 let149))
(define-fun let211 () Int fresh_pf49_cmp_bit7)
(define-fun let212 () Int (* let211 let153))
(define-fun let213 () Int fresh_pf48_cmp_bit6)
(define-fun let214 () Int (* let213 let157))
(define-fun let215 () Int fresh_pf47_cmp_bit5)
(define-fun let216 () Int (* let215 let161))
(define-fun let217 () Int fresh_pf46_cmp_bit4)
(define-fun let218 () Int (* let217 let165))
(define-fun let219 () Int fresh_pf45_cmp_bit3)
(define-fun let220 () Int (* let219 let169))
(define-fun let221 () Int fresh_pf44_cmp_bit2)
(define-fun let222 () Int (* let221 let173))
(define-fun let223 () Int fresh_pf43_cmp_bit1)
(define-fun let224 () Int (* let223 let177))
(define-fun let225 () Int fresh_pf42_cmp_bit0)
(define-fun let226 () Int (+ let225 let224 let222 let220 let218 let216 let214 let212 let210 let208 let206 let204 let202 let200 let198 let196 let194 let192 let190 let188))
(define-fun let227 () Bool (= (mod (- let226 let187) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let228 () Int (* let102 let102))
(define-fun let229 () Bool (= (mod (- let228 let102) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let230 () Int (* let189 let189))
(define-fun let231 () Bool (= (mod (- let230 let189) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let232 () Int (* let191 let191))
(define-fun let233 () Bool (= (mod (- let232 let191) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let234 () Int (* let193 let193))
(define-fun let235 () Bool (= (mod (- let234 let193) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let236 () Int (* let195 let195))
(define-fun let237 () Bool (= (mod (- let236 let195) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let238 () Int (* let197 let197))
(define-fun let239 () Bool (= (mod (- let238 let197) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let240 () Int (* let199 let199))
(define-fun let241 () Bool (= (mod (- let240 let199) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let242 () Int (* let201 let201))
(define-fun let243 () Bool (= (mod (- let242 let201) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let244 () Int (* let203 let203))
(define-fun let245 () Bool (= (mod (- let244 let203) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let246 () Int (* let205 let205))
(define-fun let247 () Bool (= (mod (- let246 let205) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let248 () Int (* let207 let207))
(define-fun let249 () Bool (= (mod (- let248 let207) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let250 () Int (* let209 let209))
(define-fun let251 () Bool (= (mod (- let250 let209) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let252 () Int (* let211 let211))
(define-fun let253 () Bool (= (mod (- let252 let211) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let254 () Int (* let213 let213))
(define-fun let255 () Bool (= (mod (- let254 let213) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let256 () Int (* let215 let215))
(define-fun let257 () Bool (= (mod (- let256 let215) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let258 () Int (* let217 let217))
(define-fun let259 () Bool (= (mod (- let258 let217) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let260 () Int (* let219 let219))
(define-fun let261 () Bool (= (mod (- let260 let219) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let262 () Int (* let221 let221))
(define-fun let263 () Bool (= (mod (- let262 let221) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let264 () Int (* let223 let223))
(define-fun let265 () Bool (= (mod (- let264 let223) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let266 () Int (* let225 let225))
(define-fun let267 () Bool (= (mod (- let266 let225) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let268 () Int 52435875175126190479447740508185965837690552500527637822603658699938580660226)
(define-fun let269 () Int fresh_pf0_div_q)
(define-fun let270 () Int (+ let269 let268))
(define-fun let271 () Int (* let103 let270))
(define-fun let272 () Bool (= (mod (- let271 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let273 () Int fresh_pf40_is_zero_inv)
(define-fun let274 () Int (* let273 let270))
(define-fun let275 () Bool (= (mod (- let274 let105) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let276 () Int (- let186))
(define-fun let277 () (_ BitVec 1) ((_ extract 18 18) let5))
(define-fun let278 () Bool (= let277 let3))
(define-fun let279 () Int (ite let278 let109 let1))
(define-fun let280 () (_ BitVec 1) ((_ extract 17 17) let5))
(define-fun let281 () Bool (= let280 let3))
(define-fun let282 () Int (ite let281 let113 let1))
(define-fun let283 () (_ BitVec 1) ((_ extract 16 16) let5))
(define-fun let284 () Bool (= let283 let3))
(define-fun let285 () Int (ite let284 let117 let1))
(define-fun let286 () (_ BitVec 1) ((_ extract 15 15) let5))
(define-fun let287 () Bool (= let286 let3))
(define-fun let288 () Int (ite let287 let121 let1))
(define-fun let289 () (_ BitVec 1) ((_ extract 14 14) let5))
(define-fun let290 () Bool (= let289 let3))
(define-fun let291 () Int (ite let290 let125 let1))
(define-fun let292 () (_ BitVec 1) ((_ extract 13 13) let5))
(define-fun let293 () Bool (= let292 let3))
(define-fun let294 () Int (ite let293 let129 let1))
(define-fun let295 () (_ BitVec 1) ((_ extract 12 12) let5))
(define-fun let296 () Bool (= let295 let3))
(define-fun let297 () Int (ite let296 let133 let1))
(define-fun let298 () (_ BitVec 1) ((_ extract 11 11) let5))
(define-fun let299 () Bool (= let298 let3))
(define-fun let300 () Int (ite let299 let137 let1))
(define-fun let301 () (_ BitVec 1) ((_ extract 10 10) let5))
(define-fun let302 () Bool (= let301 let3))
(define-fun let303 () Int (ite let302 let141 let1))
(define-fun let304 () (_ BitVec 1) ((_ extract 9 9) let5))
(define-fun let305 () Bool (= let304 let3))
(define-fun let306 () Int (ite let305 let145 let1))
(define-fun let307 () (_ BitVec 1) ((_ extract 8 8) let5))
(define-fun let308 () Bool (= let307 let3))
(define-fun let309 () Int (ite let308 let149 let1))
(define-fun let310 () (_ BitVec 1) ((_ extract 7 7) let5))
(define-fun let311 () Bool (= let310 let3))
(define-fun let312 () Int (ite let311 let153 let1))
(define-fun let313 () (_ BitVec 1) ((_ extract 6 6) let5))
(define-fun let314 () Bool (= let313 let3))
(define-fun let315 () Int (ite let314 let157 let1))
(define-fun let316 () (_ BitVec 1) ((_ extract 5 5) let5))
(define-fun let317 () Bool (= let316 let3))
(define-fun let318 () Int (ite let317 let161 let1))
(define-fun let319 () (_ BitVec 1) ((_ extract 4 4) let5))
(define-fun let320 () Bool (= let319 let3))
(define-fun let321 () Int (ite let320 let165 let1))
(define-fun let322 () (_ BitVec 1) ((_ extract 3 3) let5))
(define-fun let323 () Bool (= let322 let3))
(define-fun let324 () Int (ite let323 let169 let1))
(define-fun let325 () (_ BitVec 1) ((_ extract 2 2) let5))
(define-fun let326 () Bool (= let325 let3))
(define-fun let327 () Int (ite let326 let173 let1))
(define-fun let328 () (_ BitVec 1) ((_ extract 1 1) let5))
(define-fun let329 () Bool (= let328 let3))
(define-fun let330 () Int (ite let329 let177 let1))
(define-fun let331 () (_ BitVec 1) ((_ extract 0 0) let5))
(define-fun let332 () Bool (= let331 let3))
(define-fun let333 () Int (ite let332 let2 let1))
(define-fun let334 () Int (+ let333 let330 let327 let324 let321 let318 let315 let312 let309 let306 let303 let300 let297 let294 let291 let288 let285 let282 let279))
(define-fun let335 () Int (+ let334 let276))
(define-fun let336 () Int (* let269 let184))
(define-fun let337 () Bool (= (mod (- let336 let335) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let338 () Int fresh_pf39_div_r_bit18)
(define-fun let339 () Int (* let338 let109))
(define-fun let340 () Int fresh_pf38_div_r_bit17)
(define-fun let341 () Int (* let340 let113))
(define-fun let342 () Int fresh_pf37_div_r_bit16)
(define-fun let343 () Int (* let342 let117))
(define-fun let344 () Int fresh_pf36_div_r_bit15)
(define-fun let345 () Int (* let344 let121))
(define-fun let346 () Int fresh_pf35_div_r_bit14)
(define-fun let347 () Int (* let346 let125))
(define-fun let348 () Int fresh_pf34_div_r_bit13)
(define-fun let349 () Int (* let348 let129))
(define-fun let350 () Int fresh_pf33_div_r_bit12)
(define-fun let351 () Int (* let350 let133))
(define-fun let352 () Int fresh_pf32_div_r_bit11)
(define-fun let353 () Int (* let352 let137))
(define-fun let354 () Int fresh_pf31_div_r_bit10)
(define-fun let355 () Int (* let354 let141))
(define-fun let356 () Int fresh_pf30_div_r_bit9)
(define-fun let357 () Int (* let356 let145))
(define-fun let358 () Int fresh_pf29_div_r_bit8)
(define-fun let359 () Int (* let358 let149))
(define-fun let360 () Int fresh_pf28_div_r_bit7)
(define-fun let361 () Int (* let360 let153))
(define-fun let362 () Int fresh_pf27_div_r_bit6)
(define-fun let363 () Int (* let362 let157))
(define-fun let364 () Int fresh_pf26_div_r_bit5)
(define-fun let365 () Int (* let364 let161))
(define-fun let366 () Int fresh_pf25_div_r_bit4)
(define-fun let367 () Int (* let366 let165))
(define-fun let368 () Int fresh_pf24_div_r_bit3)
(define-fun let369 () Int (* let368 let169))
(define-fun let370 () Int fresh_pf23_div_r_bit2)
(define-fun let371 () Int (* let370 let173))
(define-fun let372 () Int fresh_pf22_div_r_bit1)
(define-fun let373 () Int (* let372 let177))
(define-fun let374 () Int fresh_pf21_div_r_bit0)
(define-fun let375 () Int (+ let374 let373 let371 let369 let367 let365 let363 let361 let359 let357 let355 let353 let351 let349 let347 let345 let343 let341 let339))
(define-fun let376 () Bool (= (mod (- let375 let186) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let377 () Int (* let338 let338))
(define-fun let378 () Bool (= (mod (- let377 let338) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let379 () Int (* let340 let340))
(define-fun let380 () Bool (= (mod (- let379 let340) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let381 () Int (* let342 let342))
(define-fun let382 () Bool (= (mod (- let381 let342) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let383 () Int (* let344 let344))
(define-fun let384 () Bool (= (mod (- let383 let344) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let385 () Int (* let346 let346))
(define-fun let386 () Bool (= (mod (- let385 let346) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let387 () Int (* let348 let348))
(define-fun let388 () Bool (= (mod (- let387 let348) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let389 () Int (* let350 let350))
(define-fun let390 () Bool (= (mod (- let389 let350) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let391 () Int (* let352 let352))
(define-fun let392 () Bool (= (mod (- let391 let352) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let393 () Int (* let354 let354))
(define-fun let394 () Bool (= (mod (- let393 let354) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let395 () Int (* let356 let356))
(define-fun let396 () Bool (= (mod (- let395 let356) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let397 () Int (* let358 let358))
(define-fun let398 () Bool (= (mod (- let397 let358) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let399 () Int (* let360 let360))
(define-fun let400 () Bool (= (mod (- let399 let360) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let401 () Int (* let362 let362))
(define-fun let402 () Bool (= (mod (- let401 let362) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let403 () Int (* let364 let364))
(define-fun let404 () Bool (= (mod (- let403 let364) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let405 () Int (* let366 let366))
(define-fun let406 () Bool (= (mod (- let405 let366) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let407 () Int (* let368 let368))
(define-fun let408 () Bool (= (mod (- let407 let368) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let409 () Int (* let370 let370))
(define-fun let410 () Bool (= (mod (- let409 let370) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let411 () Int (* let372 let372))
(define-fun let412 () Bool (= (mod (- let411 let372) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let413 () Int (* let374 let374))
(define-fun let414 () Bool (= (mod (- let413 let374) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let415 () Int (* let0 let109))
(define-fun let416 () Int (* let11 let113))
(define-fun let417 () Int (* let16 let117))
(define-fun let418 () Int (* let21 let121))
(define-fun let419 () Int (* let26 let125))
(define-fun let420 () Int (* let31 let129))
(define-fun let421 () Int (* let36 let133))
(define-fun let422 () Int (* let41 let137))
(define-fun let423 () Int (* let46 let141))
(define-fun let424 () Int (* let51 let145))
(define-fun let425 () Int (* let56 let149))
(define-fun let426 () Int (* let61 let153))
(define-fun let427 () Int (* let66 let157))
(define-fun let428 () Int (* let71 let161))
(define-fun let429 () Int (* let76 let165))
(define-fun let430 () Int (* let81 let169))
(define-fun let431 () Int (* let86 let173))
(define-fun let432 () Int (* let91 let177))
(define-fun let433 () Int (+ let96 let432 let431 let430 let429 let428 let427 let426 let425 let424 let423 let422 let421 let420 let419 let418 let417 let416 let415))
(define-fun let434 () Bool (= (mod (- let433 let269) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let435 () Int (* let0 let0))
(define-fun let436 () Bool (= (mod (- let435 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let437 () Int (* let11 let11))
(define-fun let438 () Bool (= (mod (- let437 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let439 () Int (* let16 let16))
(define-fun let440 () Bool (= (mod (- let439 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let441 () Int (* let21 let21))
(define-fun let442 () Bool (= (mod (- let441 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let443 () Int (* let26 let26))
(define-fun let444 () Bool (= (mod (- let443 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let445 () Int (* let31 let31))
(define-fun let446 () Bool (= (mod (- let445 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let447 () Int (* let36 let36))
(define-fun let448 () Bool (= (mod (- let447 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let449 () Int (* let41 let41))
(define-fun let450 () Bool (= (mod (- let449 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let451 () Int (* let46 let46))
(define-fun let452 () Bool (= (mod (- let451 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let453 () Int (* let51 let51))
(define-fun let454 () Bool (= (mod (- let453 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let455 () Int (* let56 let56))
(define-fun let456 () Bool (= (mod (- let455 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let457 () Int (* let61 let61))
(define-fun let458 () Bool (= (mod (- let457 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let459 () Int (* let66 let66))
(define-fun let460 () Bool (= (mod (- let459 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let461 () Int (* let71 let71))
(define-fun let462 () Bool (= (mod (- let461 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let463 () Int (* let76 let76))
(define-fun let464 () Bool (= (mod (- let463 let76) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let465 () Int (* let81 let81))
(define-fun let466 () Bool (= (mod (- let465 let81) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let467 () Int (* let86 let86))
(define-fun let468 () Bool (= (mod (- let467 let86) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let469 () Int (* let91 let91))
(define-fun let470 () Bool (= (mod (- let469 let91) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let471 () Int (* let96 let96))
(define-fun let472 () Bool (= (mod (- let471 let96) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let473 () Bool (and let472 let470 let468 let466 let464 let462 let460 let458 let456 let454 let452 let450 let448 let446 let444 let442 let440 let438 let436 let434 let414 let412 let410 let408 let406 let404 let402 let400 let398 let396 let394 let392 let390 let388 let386 let384 let382 let380 let378 let376 let337 let275 let272 let267 let265 let263 let261 let259 let257 let255 let253 let251 let249 let247 let245 let243 let241 let239 let237 let235 let233 let231 let229 let227 let107))
(define-fun let474 () Bool (=> let473 let101))
(define-fun let475 () Bool (not let474))
(define-fun let96!p () (Poly Int) (PConst fresh_pf2_div_q_bit0))
(define-fun let471!p () (Poly Int) (PMul let96!p let96!p))
(define-fun let91!p () (Poly Int) (PConst fresh_pf3_div_q_bit1))
(define-fun let469!p () (Poly Int) (PMul let91!p let91!p))
(define-fun let86!p () (Poly Int) (PConst fresh_pf4_div_q_bit2))
(define-fun let467!p () (Poly Int) (PMul let86!p let86!p))
(define-fun let81!p () (Poly Int) (PConst fresh_pf5_div_q_bit3))
(define-fun let465!p () (Poly Int) (PMul let81!p let81!p))
(define-fun let76!p () (Poly Int) (PConst fresh_pf6_div_q_bit4))
(define-fun let463!p () (Poly Int) (PMul let76!p let76!p))
(define-fun let71!p () (Poly Int) (PConst fresh_pf7_div_q_bit5))
(define-fun let461!p () (Poly Int) (PMul let71!p let71!p))
(define-fun let66!p () (Poly Int) (PConst fresh_pf8_div_q_bit6))
(define-fun let459!p () (Poly Int) (PMul let66!p let66!p))
(define-fun let61!p () (Poly Int) (PConst fresh_pf9_div_q_bit7))
(define-fun let457!p () (Poly Int) (PMul let61!p let61!p))
(define-fun let56!p () (Poly Int) (PConst fresh_pf10_div_q_bit8))
(define-fun let455!p () (Poly Int) (PMul let56!p let56!p))
(define-fun let51!p () (Poly Int) (PConst fresh_pf11_div_q_bit9))
(define-fun let453!p () (Poly Int) (PMul let51!p let51!p))
(define-fun let46!p () (Poly Int) (PConst fresh_pf12_div_q_bit10))
(define-fun let451!p () (Poly Int) (PMul let46!p let46!p))
(define-fun let41!p () (Poly Int) (PConst fresh_pf13_div_q_bit11))
(define-fun let449!p () (Poly Int) (PMul let41!p let41!p))
(define-fun let36!p () (Poly Int) (PConst fresh_pf14_div_q_bit12))
(define-fun let447!p () (Poly Int) (PMul let36!p let36!p))
(define-fun let31!p () (Poly Int) (PConst fresh_pf15_div_q_bit13))
(define-fun let445!p () (Poly Int) (PMul let31!p let31!p))
(define-fun let26!p () (Poly Int) (PConst fresh_pf16_div_q_bit14))
(define-fun let443!p () (Poly Int) (PMul let26!p let26!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf17_div_q_bit15))
(define-fun let441!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf18_div_q_bit16))
(define-fun let439!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let11!p () (Poly Int) (PConst fresh_pf19_div_q_bit17))
(define-fun let437!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf20_div_q_bit18))
(define-fun let435!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let177!p () (Poly Int) (PConst 2))
(define-fun let432!p () (Poly Int) (PMul let91!p let177!p))
(define-fun let173!p () (Poly Int) (PConst 4))
(define-fun let431!p () (Poly Int) (PMul let86!p let173!p))
(define-fun let169!p () (Poly Int) (PConst 8))
(define-fun let430!p () (Poly Int) (PMul let81!p let169!p))
(define-fun let165!p () (Poly Int) (PConst 16))
(define-fun let429!p () (Poly Int) (PMul let76!p let165!p))
(define-fun let161!p () (Poly Int) (PConst 32))
(define-fun let428!p () (Poly Int) (PMul let71!p let161!p))
(define-fun let157!p () (Poly Int) (PConst 64))
(define-fun let427!p () (Poly Int) (PMul let66!p let157!p))
(define-fun let153!p () (Poly Int) (PConst 128))
(define-fun let426!p () (Poly Int) (PMul let61!p let153!p))
(define-fun let149!p () (Poly Int) (PConst 256))
(define-fun let425!p () (Poly Int) (PMul let56!p let149!p))
(define-fun let145!p () (Poly Int) (PConst 512))
(define-fun let424!p () (Poly Int) (PMul let51!p let145!p))
(define-fun let141!p () (Poly Int) (PConst 1024))
(define-fun let423!p () (Poly Int) (PMul let46!p let141!p))
(define-fun let137!p () (Poly Int) (PConst 2048))
(define-fun let422!p () (Poly Int) (PMul let41!p let137!p))
(define-fun let133!p () (Poly Int) (PConst 4096))
(define-fun let421!p () (Poly Int) (PMul let36!p let133!p))
(define-fun let129!p () (Poly Int) (PConst 8192))
(define-fun let420!p () (Poly Int) (PMul let31!p let129!p))
(define-fun let125!p () (Poly Int) (PConst 16384))
(define-fun let419!p () (Poly Int) (PMul let26!p let125!p))
(define-fun let121!p () (Poly Int) (PConst 32768))
(define-fun let418!p () (Poly Int) (PMul let21!p let121!p))
(define-fun let117!p () (Poly Int) (PConst 65536))
(define-fun let417!p () (Poly Int) (PMul let16!p let117!p))
(define-fun let113!p () (Poly Int) (PConst 131072))
(define-fun let416!p () (Poly Int) (PMul let11!p let113!p))
(define-fun let109!p () (Poly Int) (PConst 262144))
(define-fun let415!p () (Poly Int) (PMul let0!p let109!p))
(define-fun let433!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let96!p let432!p) let431!p) let430!p) let429!p) let428!p) let427!p) let426!p) let425!p) let424!p) let423!p) let422!p) let421!p) let420!p) let419!p) let418!p) let417!p) let416!p) let415!p))
(define-fun let269!p () (Poly Int) (PConst fresh_pf0_div_q))
(define-fun let374!p () (Poly Int) (PConst fresh_pf21_div_r_bit0))
(define-fun let413!p () (Poly Int) (PMul let374!p let374!p))
(define-fun let372!p () (Poly Int) (PConst fresh_pf22_div_r_bit1))
(define-fun let411!p () (Poly Int) (PMul let372!p let372!p))
(define-fun let370!p () (Poly Int) (PConst fresh_pf23_div_r_bit2))
(define-fun let409!p () (Poly Int) (PMul let370!p let370!p))
(define-fun let368!p () (Poly Int) (PConst fresh_pf24_div_r_bit3))
(define-fun let407!p () (Poly Int) (PMul let368!p let368!p))
(define-fun let366!p () (Poly Int) (PConst fresh_pf25_div_r_bit4))
(define-fun let405!p () (Poly Int) (PMul let366!p let366!p))
(define-fun let364!p () (Poly Int) (PConst fresh_pf26_div_r_bit5))
(define-fun let403!p () (Poly Int) (PMul let364!p let364!p))
(define-fun let362!p () (Poly Int) (PConst fresh_pf27_div_r_bit6))
(define-fun let401!p () (Poly Int) (PMul let362!p let362!p))
(define-fun let360!p () (Poly Int) (PConst fresh_pf28_div_r_bit7))
(define-fun let399!p () (Poly Int) (PMul let360!p let360!p))
(define-fun let358!p () (Poly Int) (PConst fresh_pf29_div_r_bit8))
(define-fun let397!p () (Poly Int) (PMul let358!p let358!p))
(define-fun let356!p () (Poly Int) (PConst fresh_pf30_div_r_bit9))
(define-fun let395!p () (Poly Int) (PMul let356!p let356!p))
(define-fun let354!p () (Poly Int) (PConst fresh_pf31_div_r_bit10))
(define-fun let393!p () (Poly Int) (PMul let354!p let354!p))
(define-fun let352!p () (Poly Int) (PConst fresh_pf32_div_r_bit11))
(define-fun let391!p () (Poly Int) (PMul let352!p let352!p))
(define-fun let350!p () (Poly Int) (PConst fresh_pf33_div_r_bit12))
(define-fun let389!p () (Poly Int) (PMul let350!p let350!p))
(define-fun let348!p () (Poly Int) (PConst fresh_pf34_div_r_bit13))
(define-fun let387!p () (Poly Int) (PMul let348!p let348!p))
(define-fun let346!p () (Poly Int) (PConst fresh_pf35_div_r_bit14))
(define-fun let385!p () (Poly Int) (PMul let346!p let346!p))
(define-fun let344!p () (Poly Int) (PConst fresh_pf36_div_r_bit15))
(define-fun let383!p () (Poly Int) (PMul let344!p let344!p))
(define-fun let342!p () (Poly Int) (PConst fresh_pf37_div_r_bit16))
(define-fun let381!p () (Poly Int) (PMul let342!p let342!p))
(define-fun let340!p () (Poly Int) (PConst fresh_pf38_div_r_bit17))
(define-fun let379!p () (Poly Int) (PMul let340!p let340!p))
(define-fun let338!p () (Poly Int) (PConst fresh_pf39_div_r_bit18))
(define-fun let377!p () (Poly Int) (PMul let338!p let338!p))
(define-fun let373!p () (Poly Int) (PMul let372!p let177!p))
(define-fun let371!p () (Poly Int) (PMul let370!p let173!p))
(define-fun let369!p () (Poly Int) (PMul let368!p let169!p))
(define-fun let367!p () (Poly Int) (PMul let366!p let165!p))
(define-fun let365!p () (Poly Int) (PMul let364!p let161!p))
(define-fun let363!p () (Poly Int) (PMul let362!p let157!p))
(define-fun let361!p () (Poly Int) (PMul let360!p let153!p))
(define-fun let359!p () (Poly Int) (PMul let358!p let149!p))
(define-fun let357!p () (Poly Int) (PMul let356!p let145!p))
(define-fun let355!p () (Poly Int) (PMul let354!p let141!p))
(define-fun let353!p () (Poly Int) (PMul let352!p let137!p))
(define-fun let351!p () (Poly Int) (PMul let350!p let133!p))
(define-fun let349!p () (Poly Int) (PMul let348!p let129!p))
(define-fun let347!p () (Poly Int) (PMul let346!p let125!p))
(define-fun let345!p () (Poly Int) (PMul let344!p let121!p))
(define-fun let343!p () (Poly Int) (PMul let342!p let117!p))
(define-fun let341!p () (Poly Int) (PMul let340!p let113!p))
(define-fun let339!p () (Poly Int) (PMul let338!p let109!p))
(define-fun let375!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let374!p let373!p) let371!p) let369!p) let367!p) let365!p) let363!p) let361!p) let359!p) let357!p) let355!p) let353!p) let351!p) let349!p) let347!p) let345!p) let343!p) let341!p) let339!p))
(define-fun let186!p () (Poly Int) (PConst fresh_pf1_div_r))
(define-fun let2!p () (Poly Int) (PConst 1))
(define-fun let1!p () (Poly Int) (PConst 0))
(define-fun let183!p () (Poly Int) (PAdd (PMul (PConst sel_1) let2!p) (PMul (PSub (PConst 1) (PConst sel_1)) let1!p)))
(define-fun let180!p () (Poly Int) (PAdd (PMul (PConst sel_2) let177!p) (PMul (PSub (PConst 1) (PConst sel_2)) let1!p)))
(define-fun let176!p () (Poly Int) (PAdd (PMul (PConst sel_3) let173!p) (PMul (PSub (PConst 1) (PConst sel_3)) let1!p)))
(define-fun let172!p () (Poly Int) (PAdd (PMul (PConst sel_4) let169!p) (PMul (PSub (PConst 1) (PConst sel_4)) let1!p)))
(define-fun let168!p () (Poly Int) (PAdd (PMul (PConst sel_5) let165!p) (PMul (PSub (PConst 1) (PConst sel_5)) let1!p)))
(define-fun let164!p () (Poly Int) (PAdd (PMul (PConst sel_6) let161!p) (PMul (PSub (PConst 1) (PConst sel_6)) let1!p)))
(define-fun let160!p () (Poly Int) (PAdd (PMul (PConst sel_7) let157!p) (PMul (PSub (PConst 1) (PConst sel_7)) let1!p)))
(define-fun let156!p () (Poly Int) (PAdd (PMul (PConst sel_8) let153!p) (PMul (PSub (PConst 1) (PConst sel_8)) let1!p)))
(define-fun let152!p () (Poly Int) (PAdd (PMul (PConst sel_9) let149!p) (PMul (PSub (PConst 1) (PConst sel_9)) let1!p)))
(define-fun let148!p () (Poly Int) (PAdd (PMul (PConst sel_10) let145!p) (PMul (PSub (PConst 1) (PConst sel_10)) let1!p)))
(define-fun let144!p () (Poly Int) (PAdd (PMul (PConst sel_11) let141!p) (PMul (PSub (PConst 1) (PConst sel_11)) let1!p)))
(define-fun let140!p () (Poly Int) (PAdd (PMul (PConst sel_12) let137!p) (PMul (PSub (PConst 1) (PConst sel_12)) let1!p)))
(define-fun let136!p () (Poly Int) (PAdd (PMul (PConst sel_13) let133!p) (PMul (PSub (PConst 1) (PConst sel_13)) let1!p)))
(define-fun let132!p () (Poly Int) (PAdd (PMul (PConst sel_14) let129!p) (PMul (PSub (PConst 1) (PConst sel_14)) let1!p)))
(define-fun let128!p () (Poly Int) (PAdd (PMul (PConst sel_15) let125!p) (PMul (PSub (PConst 1) (PConst sel_15)) let1!p)))
(define-fun let124!p () (Poly Int) (PAdd (PMul (PConst sel_16) let121!p) (PMul (PSub (PConst 1) (PConst sel_16)) let1!p)))
(define-fun let120!p () (Poly Int) (PAdd (PMul (PConst sel_17) let117!p) (PMul (PSub (PConst 1) (PConst sel_17)) let1!p)))
(define-fun let116!p () (Poly Int) (PAdd (PMul (PConst sel_18) let113!p) (PMul (PSub (PConst 1) (PConst sel_18)) let1!p)))
(define-fun let112!p () (Poly Int) (PAdd (PMul (PConst sel_19) let109!p) (PMul (PSub (PConst 1) (PConst sel_19)) let1!p)))
(define-fun let184!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let183!p let180!p) let176!p) let172!p) let168!p) let164!p) let160!p) let156!p) let152!p) let148!p) let144!p) let140!p) let136!p) let132!p) let128!p) let124!p) let120!p) let116!p) let112!p))
(define-fun let336!p () (Poly Int) (PMul let269!p let184!p))
(define-fun let333!p () (Poly Int) (PAdd (PMul (PConst sel_20) let2!p) (PMul (PSub (PConst 1) (PConst sel_20)) let1!p)))
(define-fun let330!p () (Poly Int) (PAdd (PMul (PConst sel_21) let177!p) (PMul (PSub (PConst 1) (PConst sel_21)) let1!p)))
(define-fun let327!p () (Poly Int) (PAdd (PMul (PConst sel_22) let173!p) (PMul (PSub (PConst 1) (PConst sel_22)) let1!p)))
(define-fun let324!p () (Poly Int) (PAdd (PMul (PConst sel_23) let169!p) (PMul (PSub (PConst 1) (PConst sel_23)) let1!p)))
(define-fun let321!p () (Poly Int) (PAdd (PMul (PConst sel_24) let165!p) (PMul (PSub (PConst 1) (PConst sel_24)) let1!p)))
(define-fun let318!p () (Poly Int) (PAdd (PMul (PConst sel_25) let161!p) (PMul (PSub (PConst 1) (PConst sel_25)) let1!p)))
(define-fun let315!p () (Poly Int) (PAdd (PMul (PConst sel_26) let157!p) (PMul (PSub (PConst 1) (PConst sel_26)) let1!p)))
(define-fun let312!p () (Poly Int) (PAdd (PMul (PConst sel_27) let153!p) (PMul (PSub (PConst 1) (PConst sel_27)) let1!p)))
(define-fun let309!p () (Poly Int) (PAdd (PMul (PConst sel_28) let149!p) (PMul (PSub (PConst 1) (PConst sel_28)) let1!p)))
(define-fun let306!p () (Poly Int) (PAdd (PMul (PConst sel_29) let145!p) (PMul (PSub (PConst 1) (PConst sel_29)) let1!p)))
(define-fun let303!p () (Poly Int) (PAdd (PMul (PConst sel_30) let141!p) (PMul (PSub (PConst 1) (PConst sel_30)) let1!p)))
(define-fun let300!p () (Poly Int) (PAdd (PMul (PConst sel_31) let137!p) (PMul (PSub (PConst 1) (PConst sel_31)) let1!p)))
(define-fun let297!p () (Poly Int) (PAdd (PMul (PConst sel_32) let133!p) (PMul (PSub (PConst 1) (PConst sel_32)) let1!p)))
(define-fun let294!p () (Poly Int) (PAdd (PMul (PConst sel_33) let129!p) (PMul (PSub (PConst 1) (PConst sel_33)) let1!p)))
(define-fun let291!p () (Poly Int) (PAdd (PMul (PConst sel_34) let125!p) (PMul (PSub (PConst 1) (PConst sel_34)) let1!p)))
(define-fun let288!p () (Poly Int) (PAdd (PMul (PConst sel_35) let121!p) (PMul (PSub (PConst 1) (PConst sel_35)) let1!p)))
(define-fun let285!p () (Poly Int) (PAdd (PMul (PConst sel_36) let117!p) (PMul (PSub (PConst 1) (PConst sel_36)) let1!p)))
(define-fun let282!p () (Poly Int) (PAdd (PMul (PConst sel_37) let113!p) (PMul (PSub (PConst 1) (PConst sel_37)) let1!p)))
(define-fun let279!p () (Poly Int) (PAdd (PMul (PConst sel_38) let109!p) (PMul (PSub (PConst 1) (PConst sel_38)) let1!p)))
(define-fun let334!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let333!p let330!p) let327!p) let324!p) let321!p) let318!p) let315!p) let312!p) let309!p) let306!p) let303!p) let300!p) let297!p) let294!p) let291!p) let288!p) let285!p) let282!p) let279!p))
(define-fun let276!p () (Poly Int) (PNeg let186!p))
(define-fun let335!p () (Poly Int) (PAdd let334!p let276!p))
(define-fun let273!p () (Poly Int) (PConst fresh_pf40_is_zero_inv))
(define-fun let268!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938580660226))
(define-fun let270!p () (Poly Int) (PAdd let269!p let268!p))
(define-fun let274!p () (Poly Int) (PMul let273!p let270!p))
(define-fun let103!p () (Poly Int) (PConst fresh_pf41_is_zero))
(define-fun let104!p () (Poly Int) (PNeg let103!p))
(define-fun let105!p () (Poly Int) (PAdd let104!p let2!p))
(define-fun let271!p () (Poly Int) (PMul let103!p let270!p))
(define-fun let225!p () (Poly Int) (PConst fresh_pf42_cmp_bit0))
(define-fun let266!p () (Poly Int) (PMul let225!p let225!p))
(define-fun let223!p () (Poly Int) (PConst fresh_pf43_cmp_bit1))
(define-fun let264!p () (Poly Int) (PMul let223!p let223!p))
(define-fun let221!p () (Poly Int) (PConst fresh_pf44_cmp_bit2))
(define-fun let262!p () (Poly Int) (PMul let221!p let221!p))
(define-fun let219!p () (Poly Int) (PConst fresh_pf45_cmp_bit3))
(define-fun let260!p () (Poly Int) (PMul let219!p let219!p))
(define-fun let217!p () (Poly Int) (PConst fresh_pf46_cmp_bit4))
(define-fun let258!p () (Poly Int) (PMul let217!p let217!p))
(define-fun let215!p () (Poly Int) (PConst fresh_pf47_cmp_bit5))
(define-fun let256!p () (Poly Int) (PMul let215!p let215!p))
(define-fun let213!p () (Poly Int) (PConst fresh_pf48_cmp_bit6))
(define-fun let254!p () (Poly Int) (PMul let213!p let213!p))
(define-fun let211!p () (Poly Int) (PConst fresh_pf49_cmp_bit7))
(define-fun let252!p () (Poly Int) (PMul let211!p let211!p))
(define-fun let209!p () (Poly Int) (PConst fresh_pf50_cmp_bit8))
(define-fun let250!p () (Poly Int) (PMul let209!p let209!p))
(define-fun let207!p () (Poly Int) (PConst fresh_pf51_cmp_bit9))
(define-fun let248!p () (Poly Int) (PMul let207!p let207!p))
(define-fun let205!p () (Poly Int) (PConst fresh_pf52_cmp_bit10))
(define-fun let246!p () (Poly Int) (PMul let205!p let205!p))
(define-fun let203!p () (Poly Int) (PConst fresh_pf53_cmp_bit11))
(define-fun let244!p () (Poly Int) (PMul let203!p let203!p))
(define-fun let201!p () (Poly Int) (PConst fresh_pf54_cmp_bit12))
(define-fun let242!p () (Poly Int) (PMul let201!p let201!p))
(define-fun let199!p () (Poly Int) (PConst fresh_pf55_cmp_bit13))
(define-fun let240!p () (Poly Int) (PMul let199!p let199!p))
(define-fun let197!p () (Poly Int) (PConst fresh_pf56_cmp_bit14))
(define-fun let238!p () (Poly Int) (PMul let197!p let197!p))
(define-fun let195!p () (Poly Int) (PConst fresh_pf57_cmp_bit15))
(define-fun let236!p () (Poly Int) (PMul let195!p let195!p))
(define-fun let193!p () (Poly Int) (PConst fresh_pf58_cmp_bit16))
(define-fun let234!p () (Poly Int) (PMul let193!p let193!p))
(define-fun let191!p () (Poly Int) (PConst fresh_pf59_cmp_bit17))
(define-fun let232!p () (Poly Int) (PMul let191!p let191!p))
(define-fun let189!p () (Poly Int) (PConst fresh_pf60_cmp_bit18))
(define-fun let230!p () (Poly Int) (PMul let189!p let189!p))
(define-fun let102!p () (Poly Int) (PConst fresh_pf61_cmp_bit19))
(define-fun let228!p () (Poly Int) (PMul let102!p let102!p))
(define-fun let224!p () (Poly Int) (PMul let223!p let177!p))
(define-fun let222!p () (Poly Int) (PMul let221!p let173!p))
(define-fun let220!p () (Poly Int) (PMul let219!p let169!p))
(define-fun let218!p () (Poly Int) (PMul let217!p let165!p))
(define-fun let216!p () (Poly Int) (PMul let215!p let161!p))
(define-fun let214!p () (Poly Int) (PMul let213!p let157!p))
(define-fun let212!p () (Poly Int) (PMul let211!p let153!p))
(define-fun let210!p () (Poly Int) (PMul let209!p let149!p))
(define-fun let208!p () (Poly Int) (PMul let207!p let145!p))
(define-fun let206!p () (Poly Int) (PMul let205!p let141!p))
(define-fun let204!p () (Poly Int) (PMul let203!p let137!p))
(define-fun let202!p () (Poly Int) (PMul let201!p let133!p))
(define-fun let200!p () (Poly Int) (PMul let199!p let129!p))
(define-fun let198!p () (Poly Int) (PMul let197!p let125!p))
(define-fun let196!p () (Poly Int) (PMul let195!p let121!p))
(define-fun let194!p () (Poly Int) (PMul let193!p let117!p))
(define-fun let192!p () (Poly Int) (PMul let191!p let113!p))
(define-fun let190!p () (Poly Int) (PMul let189!p let109!p))
(define-fun let108!p () (Poly Int) (PConst 524288))
(define-fun let188!p () (Poly Int) (PMul let102!p let108!p))
(define-fun let226!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let225!p let224!p) let222!p) let220!p) let218!p) let216!p) let214!p) let212!p) let210!p) let208!p) let206!p) let204!p) let202!p) let200!p) let198!p) let196!p) let194!p) let192!p) let190!p) let188!p))
(define-fun let185!p () (Poly Int) (PNeg let184!p))
(define-fun let187!p () (Poly Int) (PAdd (PAdd let186!p let185!p) let108!p))
(define-fun let106!p () (Poly Int) (PMul let105!p let102!p))
; native part
(assert (>= fresh_pf20_div_q_bit18 0)) ; native 0
(assert (< fresh_pf20_div_q_bit18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf19_div_q_bit17 0)) ; native 2
(assert (< fresh_pf19_div_q_bit17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf18_div_q_bit16 0)) ; native 4
(assert (< fresh_pf18_div_q_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf17_div_q_bit15 0)) ; native 6
(assert (< fresh_pf17_div_q_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf16_div_q_bit14 0)) ; native 8
(assert (< fresh_pf16_div_q_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf15_div_q_bit13 0)) ; native 10
(assert (< fresh_pf15_div_q_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf14_div_q_bit12 0)) ; native 12
(assert (< fresh_pf14_div_q_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf13_div_q_bit11 0)) ; native 14
(assert (< fresh_pf13_div_q_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf12_div_q_bit10 0)) ; native 16
(assert (< fresh_pf12_div_q_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf11_div_q_bit9 0)) ; native 18
(assert (< fresh_pf11_div_q_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf10_div_q_bit8 0)) ; native 20
(assert (< fresh_pf10_div_q_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf9_div_q_bit7 0)) ; native 22
(assert (< fresh_pf9_div_q_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf8_div_q_bit6 0)) ; native 24
(assert (< fresh_pf8_div_q_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf7_div_q_bit5 0)) ; native 26
(assert (< fresh_pf7_div_q_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf6_div_q_bit4 0)) ; native 28
(assert (< fresh_pf6_div_q_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf5_div_q_bit3 0)) ; native 30
(assert (< fresh_pf5_div_q_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf4_div_q_bit2 0)) ; native 32
(assert (< fresh_pf4_div_q_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf3_div_q_bit1 0)) ; native 34
(assert (< fresh_pf3_div_q_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf2_div_q_bit0 0)) ; native 36
(assert (< fresh_pf2_div_q_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf61_cmp_bit19 0)) ; native 38
(assert (< fresh_pf61_cmp_bit19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= fresh_pf41_is_zero 0)) ; native 40
(assert (< fresh_pf41_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= fresh_pf1_div_r 0)) ; native 42
(assert (< fresh_pf1_div_r 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= fresh_pf60_cmp_bit18 0)) ; native 44
(assert (< fresh_pf60_cmp_bit18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= fresh_pf59_cmp_bit17 0)) ; native 46
(assert (< fresh_pf59_cmp_bit17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= fresh_pf58_cmp_bit16 0)) ; native 48
(assert (< fresh_pf58_cmp_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= fresh_pf57_cmp_bit15 0)) ; native 50
(assert (< fresh_pf57_cmp_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= fresh_pf56_cmp_bit14 0)) ; native 52
(assert (< fresh_pf56_cmp_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= fresh_pf55_cmp_bit13 0)) ; native 54
(assert (< fresh_pf55_cmp_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= fresh_pf54_cmp_bit12 0)) ; native 56
(assert (< fresh_pf54_cmp_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= fresh_pf53_cmp_bit11 0)) ; native 58
(assert (< fresh_pf53_cmp_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= fresh_pf52_cmp_bit10 0)) ; native 60
(assert (< fresh_pf52_cmp_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= fresh_pf51_cmp_bit9 0)) ; native 62
(assert (< fresh_pf51_cmp_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= fresh_pf50_cmp_bit8 0)) ; native 64
(assert (< fresh_pf50_cmp_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= fresh_pf49_cmp_bit7 0)) ; native 66
(assert (< fresh_pf49_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= fresh_pf48_cmp_bit6 0)) ; native 68
(assert (< fresh_pf48_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= fresh_pf47_cmp_bit5 0)) ; native 70
(assert (< fresh_pf47_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= fresh_pf46_cmp_bit4 0)) ; native 72
(assert (< fresh_pf46_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= fresh_pf45_cmp_bit3 0)) ; native 74
(assert (< fresh_pf45_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert (>= fresh_pf44_cmp_bit2 0)) ; native 76
(assert (< fresh_pf44_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 77
(assert (>= fresh_pf43_cmp_bit1 0)) ; native 78
(assert (< fresh_pf43_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 79
(assert (>= fresh_pf42_cmp_bit0 0)) ; native 80
(assert (< fresh_pf42_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 81
(assert (>= fresh_pf0_div_q 0)) ; native 82
(assert (< fresh_pf0_div_q 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 83
(assert (>= fresh_pf40_is_zero_inv 0)) ; native 84
(assert (< fresh_pf40_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 85
(assert (>= fresh_pf39_div_r_bit18 0)) ; native 86
(assert (< fresh_pf39_div_r_bit18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 87
(assert (>= fresh_pf38_div_r_bit17 0)) ; native 88
(assert (< fresh_pf38_div_r_bit17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 89
(assert (>= fresh_pf37_div_r_bit16 0)) ; native 90
(assert (< fresh_pf37_div_r_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 91
(assert (>= fresh_pf36_div_r_bit15 0)) ; native 92
(assert (< fresh_pf36_div_r_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 93
(assert (>= fresh_pf35_div_r_bit14 0)) ; native 94
(assert (< fresh_pf35_div_r_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 95
(assert (>= fresh_pf34_div_r_bit13 0)) ; native 96
(assert (< fresh_pf34_div_r_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 97
(assert (>= fresh_pf33_div_r_bit12 0)) ; native 98
(assert (< fresh_pf33_div_r_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 99
(assert (>= fresh_pf32_div_r_bit11 0)) ; native 100
(assert (< fresh_pf32_div_r_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 101
(assert (>= fresh_pf31_div_r_bit10 0)) ; native 102
(assert (< fresh_pf31_div_r_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 103
(assert (>= fresh_pf30_div_r_bit9 0)) ; native 104
(assert (< fresh_pf30_div_r_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 105
(assert (>= fresh_pf29_div_r_bit8 0)) ; native 106
(assert (< fresh_pf29_div_r_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 107
(assert (>= fresh_pf28_div_r_bit7 0)) ; native 108
(assert (< fresh_pf28_div_r_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 109
(assert (>= fresh_pf27_div_r_bit6 0)) ; native 110
(assert (< fresh_pf27_div_r_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 111
(assert (>= fresh_pf26_div_r_bit5 0)) ; native 112
(assert (< fresh_pf26_div_r_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 113
(assert (>= fresh_pf25_div_r_bit4 0)) ; native 114
(assert (< fresh_pf25_div_r_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 115
(assert (>= fresh_pf24_div_r_bit3 0)) ; native 116
(assert (< fresh_pf24_div_r_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 117
(assert (>= fresh_pf23_div_r_bit2 0)) ; native 118
(assert (< fresh_pf23_div_r_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 119
(assert (>= fresh_pf22_div_r_bit1 0)) ; native 120
(assert (< fresh_pf22_div_r_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 121
(assert (>= fresh_pf21_div_r_bit0 0)) ; native 122
(assert (< fresh_pf21_div_r_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 123
(assert let472) ; native 124
(assert let470) ; native 125
(assert let468) ; native 126
(assert let466) ; native 127
(assert let464) ; native 128
(assert let462) ; native 129
(assert let460) ; native 130
(assert let458) ; native 131
(assert let456) ; native 132
(assert let454) ; native 133
(assert let452) ; native 134
(assert let450) ; native 135
(assert let448) ; native 136
(assert let446) ; native 137
(assert let444) ; native 138
(assert let442) ; native 139
(assert let440) ; native 140
(assert let438) ; native 141
(assert let436) ; native 142
(assert let434) ; native 143
(assert let414) ; native 144
(assert let412) ; native 145
(assert let410) ; native 146
(assert let408) ; native 147
(assert let406) ; native 148
(assert let404) ; native 149
(assert let402) ; native 150
(assert let400) ; native 151
(assert let398) ; native 152
(assert let396) ; native 153
(assert let394) ; native 154
(assert let392) ; native 155
(assert let390) ; native 156
(assert let388) ; native 157
(assert let386) ; native 158
(assert let384) ; native 159
(assert let382) ; native 160
(assert let380) ; native 161
(assert let378) ; native 162
(assert let376) ; native 163
(assert let337) ; native 164
(assert let275) ; native 165
(assert let272) ; native 166
(assert let267) ; native 167
(assert let265) ; native 168
(assert let263) ; native 169
(assert let261) ; native 170
(assert let259) ; native 171
(assert let257) ; native 172
(assert let255) ; native 173
(assert let253) ; native 174
(assert let251) ; native 175
(assert let249) ; native 176
(assert let247) ; native 177
(assert let245) ; native 178
(assert let243) ; native 179
(assert let241) ; native 180
(assert let239) ; native 181
(assert let237) ; native 182
(assert let235) ; native 183
(assert let233) ; native 184
(assert let231) ; native 185
(assert let229) ; native 186
(assert let227) ; native 187
(assert let107) ; native 188
(assert (not let101)) ; native 189
; selector definitions
(assert (= sel_1 (ite let182 1 0))) ; def sel_1
(assert (= sel_2 (ite let179 1 0))) ; def sel_2
(assert (= sel_3 (ite let175 1 0))) ; def sel_3
(assert (= sel_4 (ite let171 1 0))) ; def sel_4
(assert (= sel_5 (ite let167 1 0))) ; def sel_5
(assert (= sel_6 (ite let163 1 0))) ; def sel_6
(assert (= sel_7 (ite let159 1 0))) ; def sel_7
(assert (= sel_8 (ite let155 1 0))) ; def sel_8
(assert (= sel_9 (ite let151 1 0))) ; def sel_9
(assert (= sel_10 (ite let147 1 0))) ; def sel_10
(assert (= sel_11 (ite let143 1 0))) ; def sel_11
(assert (= sel_12 (ite let139 1 0))) ; def sel_12
(assert (= sel_13 (ite let135 1 0))) ; def sel_13
(assert (= sel_14 (ite let131 1 0))) ; def sel_14
(assert (= sel_15 (ite let127 1 0))) ; def sel_15
(assert (= sel_16 (ite let123 1 0))) ; def sel_16
(assert (= sel_17 (ite let119 1 0))) ; def sel_17
(assert (= sel_18 (ite let115 1 0))) ; def sel_18
(assert (= sel_19 (ite let111 1 0))) ; def sel_19
(assert (= sel_20 (ite let332 1 0))) ; def sel_20
(assert (= sel_21 (ite let329 1 0))) ; def sel_21
(assert (= sel_22 (ite let326 1 0))) ; def sel_22
(assert (= sel_23 (ite let323 1 0))) ; def sel_23
(assert (= sel_24 (ite let320 1 0))) ; def sel_24
(assert (= sel_25 (ite let317 1 0))) ; def sel_25
(assert (= sel_26 (ite let314 1 0))) ; def sel_26
(assert (= sel_27 (ite let311 1 0))) ; def sel_27
(assert (= sel_28 (ite let308 1 0))) ; def sel_28
(assert (= sel_29 (ite let305 1 0))) ; def sel_29
(assert (= sel_30 (ite let302 1 0))) ; def sel_30
(assert (= sel_31 (ite let299 1 0))) ; def sel_31
(assert (= sel_32 (ite let296 1 0))) ; def sel_32
(assert (= sel_33 (ite let293 1 0))) ; def sel_33
(assert (= sel_34 (ite let290 1 0))) ; def sel_34
(assert (= sel_35 (ite let287 1 0))) ; def sel_35
(assert (= sel_36 (ite let284 1 0))) ; def sel_36
(assert (= sel_37 (ite let281 1 0))) ; def sel_37
(assert (= sel_38 (ite let278 1 0))) ; def sel_38
; algebraic part
(assert (eqmodP1 let471!p let96!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 124
(assert (eqmodP1 let469!p let91!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 125
(assert (eqmodP1 let467!p let86!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 126
(assert (eqmodP1 let465!p let81!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 127
(assert (eqmodP1 let463!p let76!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 128
(assert (eqmodP1 let461!p let71!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 129
(assert (eqmodP1 let459!p let66!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 130
(assert (eqmodP1 let457!p let61!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 131
(assert (eqmodP1 let455!p let56!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 132
(assert (eqmodP1 let453!p let51!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 133
(assert (eqmodP1 let451!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 134
(assert (eqmodP1 let449!p let41!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 135
(assert (eqmodP1 let447!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 136
(assert (eqmodP1 let445!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 137
(assert (eqmodP1 let443!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 138
(assert (eqmodP1 let441!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 139
(assert (eqmodP1 let439!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 140
(assert (eqmodP1 let437!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 141
(assert (eqmodP1 let435!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 142
(assert (eqmodP1 let433!p let269!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 143
(assert (eqmodP1 let413!p let374!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 144
(assert (eqmodP1 let411!p let372!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 145
(assert (eqmodP1 let409!p let370!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 146
(assert (eqmodP1 let407!p let368!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 147
(assert (eqmodP1 let405!p let366!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 148
(assert (eqmodP1 let403!p let364!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 149
(assert (eqmodP1 let401!p let362!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 150
(assert (eqmodP1 let399!p let360!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 151
(assert (eqmodP1 let397!p let358!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 152
(assert (eqmodP1 let395!p let356!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 153
(assert (eqmodP1 let393!p let354!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 154
(assert (eqmodP1 let391!p let352!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 155
(assert (eqmodP1 let389!p let350!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 156
(assert (eqmodP1 let387!p let348!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 157
(assert (eqmodP1 let385!p let346!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 158
(assert (eqmodP1 let383!p let344!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 159
(assert (eqmodP1 let381!p let342!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 160
(assert (eqmodP1 let379!p let340!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 161
(assert (eqmodP1 let377!p let338!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 162
(assert (eqmodP1 let375!p let186!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 163
(assert (eqmodP1 let336!p let335!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 164
(assert (eqmodP1 let274!p let105!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 165
(assert (eqmodP1 let271!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 166
(assert (eqmodP1 let266!p let225!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 167
(assert (eqmodP1 let264!p let223!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 168
(assert (eqmodP1 let262!p let221!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 169
(assert (eqmodP1 let260!p let219!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 170
(assert (eqmodP1 let258!p let217!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 171
(assert (eqmodP1 let256!p let215!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 172
(assert (eqmodP1 let254!p let213!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 173
(assert (eqmodP1 let252!p let211!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 174
(assert (eqmodP1 let250!p let209!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 175
(assert (eqmodP1 let248!p let207!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 176
(assert (eqmodP1 let246!p let205!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 177
(assert (eqmodP1 let244!p let203!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 178
(assert (eqmodP1 let242!p let201!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 179
(assert (eqmodP1 let240!p let199!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 180
(assert (eqmodP1 let238!p let197!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 181
(assert (eqmodP1 let236!p let195!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 182
(assert (eqmodP1 let234!p let193!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 183
(assert (eqmodP1 let232!p let191!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 184
(assert (eqmodP1 let230!p let189!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 185
(assert (eqmodP1 let228!p let102!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 186
(assert (eqmodP1 let226!p let187!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 187
(assert (eqmodP1 let106!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 188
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
(check-sat)
(exit)
