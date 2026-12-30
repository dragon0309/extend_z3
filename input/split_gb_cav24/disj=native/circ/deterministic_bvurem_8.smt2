; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvurem_8.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 66/66/66/66 disj 0/0/0/0 neg 1/1/1/1 other 124/0/124/0; selectors 0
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
(declare-fun fresh_pf46_div_r_bit7 () Int)
(declare-fun fresh_pf45_div_r_bit6 () Int)
(declare-fun fresh_pf44_div_r_bit5 () Int)
(declare-fun fresh_pf43_div_r_bit4 () Int)
(declare-fun fresh_pf42_div_r_bit3 () Int)
(declare-fun fresh_pf41_div_r_bit2 () Int)
(declare-fun fresh_pf40_div_r_bit1 () Int)
(declare-fun fresh_pf39_div_r_bit0 () Int)
(declare-fun fresh_pf17_div_r_bit7 () Int)
(declare-fun fresh_pf16_div_r_bit6 () Int)
(declare-fun fresh_pf15_div_r_bit5 () Int)
(declare-fun fresh_pf14_div_r_bit4 () Int)
(declare-fun fresh_pf13_div_r_bit3 () Int)
(declare-fun fresh_pf12_div_r_bit2 () Int)
(declare-fun fresh_pf11_div_r_bit1 () Int)
(declare-fun fresh_pf10_div_r_bit0 () Int)
(declare-fun b_def_2_uint () Int)
(declare-fun b_def_1_uint () Int)
(declare-fun a_def_2_uint () Int)
(declare-fun a_def_1_uint () Int)
(declare-fun fresh_pf57_cmp_bit8 () Int)
(declare-fun fresh_pf48_is_zero () Int)
(declare-fun fresh_pf30_div_r () Int)
(declare-fun fresh_pf56_cmp_bit7 () Int)
(declare-fun fresh_pf55_cmp_bit6 () Int)
(declare-fun fresh_pf54_cmp_bit5 () Int)
(declare-fun fresh_pf53_cmp_bit4 () Int)
(declare-fun fresh_pf52_cmp_bit3 () Int)
(declare-fun fresh_pf51_cmp_bit2 () Int)
(declare-fun fresh_pf50_cmp_bit1 () Int)
(declare-fun fresh_pf49_cmp_bit0 () Int)
(declare-fun fresh_pf29_div_q () Int)
(declare-fun fresh_pf47_is_zero_inv () Int)
(declare-fun fresh_pf38_div_q_bit7 () Int)
(declare-fun fresh_pf37_div_q_bit6 () Int)
(declare-fun fresh_pf36_div_q_bit5 () Int)
(declare-fun fresh_pf35_div_q_bit4 () Int)
(declare-fun fresh_pf34_div_q_bit3 () Int)
(declare-fun fresh_pf33_div_q_bit2 () Int)
(declare-fun fresh_pf32_div_q_bit1 () Int)
(declare-fun fresh_pf31_div_q_bit0 () Int)
(declare-fun fresh_pf28_cmp_bit8 () Int)
(declare-fun fresh_pf19_is_zero () Int)
(declare-fun fresh_pf1_div_r () Int)
(declare-fun fresh_pf27_cmp_bit7 () Int)
(declare-fun fresh_pf26_cmp_bit6 () Int)
(declare-fun fresh_pf25_cmp_bit5 () Int)
(declare-fun fresh_pf24_cmp_bit4 () Int)
(declare-fun fresh_pf23_cmp_bit3 () Int)
(declare-fun fresh_pf22_cmp_bit2 () Int)
(declare-fun fresh_pf21_cmp_bit1 () Int)
(declare-fun fresh_pf20_cmp_bit0 () Int)
(declare-fun fresh_pf0_div_q () Int)
(declare-fun fresh_pf18_is_zero_inv () Int)
(declare-fun fresh_pf9_div_q_bit7 () Int)
(declare-fun fresh_pf8_div_q_bit6 () Int)
(declare-fun fresh_pf7_div_q_bit5 () Int)
(declare-fun fresh_pf6_div_q_bit4 () Int)
(declare-fun fresh_pf5_div_q_bit3 () Int)
(declare-fun fresh_pf4_div_q_bit2 () Int)
(declare-fun fresh_pf3_div_q_bit1 () Int)
(declare-fun fresh_pf2_div_q_bit0 () Int)
(define-fun let0 () Int 128)
(define-fun let1 () Int fresh_pf46_div_r_bit7)
(define-fun let2 () Int (* let1 let0))
(define-fun let3 () Int 64)
(define-fun let4 () Int fresh_pf45_div_r_bit6)
(define-fun let5 () Int (* let4 let3))
(define-fun let6 () Int 32)
(define-fun let7 () Int fresh_pf44_div_r_bit5)
(define-fun let8 () Int (* let7 let6))
(define-fun let9 () Int 16)
(define-fun let10 () Int fresh_pf43_div_r_bit4)
(define-fun let11 () Int (* let10 let9))
(define-fun let12 () Int 8)
(define-fun let13 () Int fresh_pf42_div_r_bit3)
(define-fun let14 () Int (* let13 let12))
(define-fun let15 () Int 4)
(define-fun let16 () Int fresh_pf41_div_r_bit2)
(define-fun let17 () Int (* let16 let15))
(define-fun let18 () Int 2)
(define-fun let19 () Int fresh_pf40_div_r_bit1)
(define-fun let20 () Int (* let19 let18))
(define-fun let21 () Int fresh_pf39_div_r_bit0)
(define-fun let22 () Int (+ let21 let20 let17 let14 let11 let8 let5 let2))
(define-fun let23 () Int fresh_pf17_div_r_bit7)
(define-fun let24 () Int (* let23 let0))
(define-fun let25 () Int fresh_pf16_div_r_bit6)
(define-fun let26 () Int (* let25 let3))
(define-fun let27 () Int fresh_pf15_div_r_bit5)
(define-fun let28 () Int (* let27 let6))
(define-fun let29 () Int fresh_pf14_div_r_bit4)
(define-fun let30 () Int (* let29 let9))
(define-fun let31 () Int fresh_pf13_div_r_bit3)
(define-fun let32 () Int (* let31 let12))
(define-fun let33 () Int fresh_pf12_div_r_bit2)
(define-fun let34 () Int (* let33 let15))
(define-fun let35 () Int fresh_pf11_div_r_bit1)
(define-fun let36 () Int (* let35 let18))
(define-fun let37 () Int fresh_pf10_div_r_bit0)
(define-fun let38 () Int (+ let37 let36 let34 let32 let30 let28 let26 let24))
(define-fun let39 () Bool (= (mod (- let38 let22) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let40 () Int b_def_2_uint)
(define-fun let41 () Int b_def_1_uint)
(define-fun let42 () Bool (= (mod (- let41 let40) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let43 () Int a_def_2_uint)
(define-fun let44 () Int a_def_1_uint)
(define-fun let45 () Bool (= (mod (- let44 let43) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Bool (and let45 let42))
(define-fun let47 () Int 0)
(define-fun let48 () Int fresh_pf57_cmp_bit8)
(define-fun let49 () Int 1)
(define-fun let50 () Int fresh_pf48_is_zero)
(define-fun let51 () Int (- let50))
(define-fun let52 () Int (+ let51 let49))
(define-fun let53 () Int (* let52 let48))
(define-fun let54 () Bool (= (mod (- let53 let47) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let55 () Int 256)
(define-fun let56 () Int (- let40))
(define-fun let57 () Int fresh_pf30_div_r)
(define-fun let58 () Int (+ let57 let56 let55))
(define-fun let59 () Int (* let48 let55))
(define-fun let60 () Int fresh_pf56_cmp_bit7)
(define-fun let61 () Int (* let60 let0))
(define-fun let62 () Int fresh_pf55_cmp_bit6)
(define-fun let63 () Int (* let62 let3))
(define-fun let64 () Int fresh_pf54_cmp_bit5)
(define-fun let65 () Int (* let64 let6))
(define-fun let66 () Int fresh_pf53_cmp_bit4)
(define-fun let67 () Int (* let66 let9))
(define-fun let68 () Int fresh_pf52_cmp_bit3)
(define-fun let69 () Int (* let68 let12))
(define-fun let70 () Int fresh_pf51_cmp_bit2)
(define-fun let71 () Int (* let70 let15))
(define-fun let72 () Int fresh_pf50_cmp_bit1)
(define-fun let73 () Int (* let72 let18))
(define-fun let74 () Int fresh_pf49_cmp_bit0)
(define-fun let75 () Int (+ let74 let73 let71 let69 let67 let65 let63 let61 let59))
(define-fun let76 () Bool (= (mod (- let75 let58) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let77 () Int (* let48 let48))
(define-fun let78 () Bool (= (mod (- let77 let48) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let79 () Int (* let60 let60))
(define-fun let80 () Bool (= (mod (- let79 let60) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let81 () Int (* let62 let62))
(define-fun let82 () Bool (= (mod (- let81 let62) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let83 () Int (* let64 let64))
(define-fun let84 () Bool (= (mod (- let83 let64) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let85 () Int (* let66 let66))
(define-fun let86 () Bool (= (mod (- let85 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let87 () Int (* let68 let68))
(define-fun let88 () Bool (= (mod (- let87 let68) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let89 () Int (* let70 let70))
(define-fun let90 () Bool (= (mod (- let89 let70) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let91 () Int (* let72 let72))
(define-fun let92 () Bool (= (mod (- let91 let72) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let93 () Int (* let74 let74))
(define-fun let94 () Bool (= (mod (- let93 let74) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let95 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184258)
(define-fun let96 () Int fresh_pf29_div_q)
(define-fun let97 () Int (+ let96 let95))
(define-fun let98 () Int (* let50 let97))
(define-fun let99 () Bool (= (mod (- let98 let47) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let100 () Int fresh_pf47_is_zero_inv)
(define-fun let101 () Int (* let100 let97))
(define-fun let102 () Bool (= (mod (- let101 let52) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let103 () Int (- let57))
(define-fun let104 () Int (+ let43 let103))
(define-fun let105 () Int (* let96 let40))
(define-fun let106 () Bool (= (mod (- let105 let104) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let107 () Bool (= (mod (- let22 let57) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let108 () Int (* let1 let1))
(define-fun let109 () Bool (= (mod (- let108 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let110 () Int (* let4 let4))
(define-fun let111 () Bool (= (mod (- let110 let4) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let112 () Int (* let7 let7))
(define-fun let113 () Bool (= (mod (- let112 let7) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let114 () Int (* let10 let10))
(define-fun let115 () Bool (= (mod (- let114 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let116 () Int (* let13 let13))
(define-fun let117 () Bool (= (mod (- let116 let13) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let118 () Int (* let16 let16))
(define-fun let119 () Bool (= (mod (- let118 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let120 () Int (* let19 let19))
(define-fun let121 () Bool (= (mod (- let120 let19) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let122 () Int (* let21 let21))
(define-fun let123 () Bool (= (mod (- let122 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let124 () Int fresh_pf38_div_q_bit7)
(define-fun let125 () Int (* let124 let0))
(define-fun let126 () Int fresh_pf37_div_q_bit6)
(define-fun let127 () Int (* let126 let3))
(define-fun let128 () Int fresh_pf36_div_q_bit5)
(define-fun let129 () Int (* let128 let6))
(define-fun let130 () Int fresh_pf35_div_q_bit4)
(define-fun let131 () Int (* let130 let9))
(define-fun let132 () Int fresh_pf34_div_q_bit3)
(define-fun let133 () Int (* let132 let12))
(define-fun let134 () Int fresh_pf33_div_q_bit2)
(define-fun let135 () Int (* let134 let15))
(define-fun let136 () Int fresh_pf32_div_q_bit1)
(define-fun let137 () Int (* let136 let18))
(define-fun let138 () Int fresh_pf31_div_q_bit0)
(define-fun let139 () Int (+ let138 let137 let135 let133 let131 let129 let127 let125))
(define-fun let140 () Bool (= (mod (- let139 let96) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let141 () Int (* let124 let124))
(define-fun let142 () Bool (= (mod (- let141 let124) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let143 () Int (* let126 let126))
(define-fun let144 () Bool (= (mod (- let143 let126) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let145 () Int (* let128 let128))
(define-fun let146 () Bool (= (mod (- let145 let128) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let147 () Int (* let130 let130))
(define-fun let148 () Bool (= (mod (- let147 let130) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let149 () Int (* let132 let132))
(define-fun let150 () Bool (= (mod (- let149 let132) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let151 () Int (* let134 let134))
(define-fun let152 () Bool (= (mod (- let151 let134) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let153 () Int (* let136 let136))
(define-fun let154 () Bool (= (mod (- let153 let136) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let155 () Int (* let138 let138))
(define-fun let156 () Bool (= (mod (- let155 let138) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let157 () Bool (and let156 let154 let152 let150 let148 let146 let144 let142 let140 let123 let121 let119 let117 let115 let113 let111 let109 let107 let106 let102 let99 let94 let92 let90 let88 let86 let84 let82 let80 let78 let76 let54))
(define-fun let158 () Int fresh_pf28_cmp_bit8)
(define-fun let159 () Int fresh_pf19_is_zero)
(define-fun let160 () Int (- let159))
(define-fun let161 () Int (+ let160 let49))
(define-fun let162 () Int (* let161 let158))
(define-fun let163 () Bool (= (mod (- let162 let47) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let164 () Int (- let41))
(define-fun let165 () Int fresh_pf1_div_r)
(define-fun let166 () Int (+ let165 let164 let55))
(define-fun let167 () Int (* let158 let55))
(define-fun let168 () Int fresh_pf27_cmp_bit7)
(define-fun let169 () Int (* let168 let0))
(define-fun let170 () Int fresh_pf26_cmp_bit6)
(define-fun let171 () Int (* let170 let3))
(define-fun let172 () Int fresh_pf25_cmp_bit5)
(define-fun let173 () Int (* let172 let6))
(define-fun let174 () Int fresh_pf24_cmp_bit4)
(define-fun let175 () Int (* let174 let9))
(define-fun let176 () Int fresh_pf23_cmp_bit3)
(define-fun let177 () Int (* let176 let12))
(define-fun let178 () Int fresh_pf22_cmp_bit2)
(define-fun let179 () Int (* let178 let15))
(define-fun let180 () Int fresh_pf21_cmp_bit1)
(define-fun let181 () Int (* let180 let18))
(define-fun let182 () Int fresh_pf20_cmp_bit0)
(define-fun let183 () Int (+ let182 let181 let179 let177 let175 let173 let171 let169 let167))
(define-fun let184 () Bool (= (mod (- let183 let166) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let185 () Int (* let158 let158))
(define-fun let186 () Bool (= (mod (- let185 let158) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let187 () Int (* let168 let168))
(define-fun let188 () Bool (= (mod (- let187 let168) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let189 () Int (* let170 let170))
(define-fun let190 () Bool (= (mod (- let189 let170) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let191 () Int (* let172 let172))
(define-fun let192 () Bool (= (mod (- let191 let172) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let193 () Int (* let174 let174))
(define-fun let194 () Bool (= (mod (- let193 let174) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let195 () Int (* let176 let176))
(define-fun let196 () Bool (= (mod (- let195 let176) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let197 () Int (* let178 let178))
(define-fun let198 () Bool (= (mod (- let197 let178) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let199 () Int (* let180 let180))
(define-fun let200 () Bool (= (mod (- let199 let180) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let201 () Int (* let182 let182))
(define-fun let202 () Bool (= (mod (- let201 let182) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let203 () Int fresh_pf0_div_q)
(define-fun let204 () Int (+ let203 let95))
(define-fun let205 () Int (* let159 let204))
(define-fun let206 () Bool (= (mod (- let205 let47) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let207 () Int fresh_pf18_is_zero_inv)
(define-fun let208 () Int (* let207 let204))
(define-fun let209 () Bool (= (mod (- let208 let161) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let210 () Int (- let165))
(define-fun let211 () Int (+ let44 let210))
(define-fun let212 () Int (* let203 let41))
(define-fun let213 () Bool (= (mod (- let212 let211) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let214 () Bool (= (mod (- let38 let165) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let215 () Int (* let23 let23))
(define-fun let216 () Bool (= (mod (- let215 let23) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let217 () Int (* let25 let25))
(define-fun let218 () Bool (= (mod (- let217 let25) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let219 () Int (* let27 let27))
(define-fun let220 () Bool (= (mod (- let219 let27) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let221 () Int (* let29 let29))
(define-fun let222 () Bool (= (mod (- let221 let29) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let223 () Int (* let31 let31))
(define-fun let224 () Bool (= (mod (- let223 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let225 () Int (* let33 let33))
(define-fun let226 () Bool (= (mod (- let225 let33) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let227 () Int (* let35 let35))
(define-fun let228 () Bool (= (mod (- let227 let35) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let229 () Int (* let37 let37))
(define-fun let230 () Bool (= (mod (- let229 let37) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let231 () Int fresh_pf9_div_q_bit7)
(define-fun let232 () Int (* let231 let0))
(define-fun let233 () Int fresh_pf8_div_q_bit6)
(define-fun let234 () Int (* let233 let3))
(define-fun let235 () Int fresh_pf7_div_q_bit5)
(define-fun let236 () Int (* let235 let6))
(define-fun let237 () Int fresh_pf6_div_q_bit4)
(define-fun let238 () Int (* let237 let9))
(define-fun let239 () Int fresh_pf5_div_q_bit3)
(define-fun let240 () Int (* let239 let12))
(define-fun let241 () Int fresh_pf4_div_q_bit2)
(define-fun let242 () Int (* let241 let15))
(define-fun let243 () Int fresh_pf3_div_q_bit1)
(define-fun let244 () Int (* let243 let18))
(define-fun let245 () Int fresh_pf2_div_q_bit0)
(define-fun let246 () Int (+ let245 let244 let242 let240 let238 let236 let234 let232))
(define-fun let247 () Bool (= (mod (- let246 let203) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let248 () Int (* let231 let231))
(define-fun let249 () Bool (= (mod (- let248 let231) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let250 () Int (* let233 let233))
(define-fun let251 () Bool (= (mod (- let250 let233) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let252 () Int (* let235 let235))
(define-fun let253 () Bool (= (mod (- let252 let235) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let254 () Int (* let237 let237))
(define-fun let255 () Bool (= (mod (- let254 let237) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let256 () Int (* let239 let239))
(define-fun let257 () Bool (= (mod (- let256 let239) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let258 () Int (* let241 let241))
(define-fun let259 () Bool (= (mod (- let258 let241) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let260 () Int (* let243 let243))
(define-fun let261 () Bool (= (mod (- let260 let243) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let262 () Int (* let245 let245))
(define-fun let263 () Bool (= (mod (- let262 let245) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let264 () Bool (and let263 let261 let259 let257 let255 let253 let251 let249 let247 let230 let228 let226 let224 let222 let220 let218 let216 let214 let213 let209 let206 let202 let200 let198 let196 let194 let192 let190 let188 let186 let184 let163))
(define-fun let265 () Bool (and let264 let157 let46))
(define-fun let266 () Bool (=> let265 let39))
(define-fun let267 () Bool (not let266))
(define-fun let245!p () (Poly Int) (PConst fresh_pf2_div_q_bit0))
(define-fun let262!p () (Poly Int) (PMul let245!p let245!p))
(define-fun let243!p () (Poly Int) (PConst fresh_pf3_div_q_bit1))
(define-fun let260!p () (Poly Int) (PMul let243!p let243!p))
(define-fun let241!p () (Poly Int) (PConst fresh_pf4_div_q_bit2))
(define-fun let258!p () (Poly Int) (PMul let241!p let241!p))
(define-fun let239!p () (Poly Int) (PConst fresh_pf5_div_q_bit3))
(define-fun let256!p () (Poly Int) (PMul let239!p let239!p))
(define-fun let237!p () (Poly Int) (PConst fresh_pf6_div_q_bit4))
(define-fun let254!p () (Poly Int) (PMul let237!p let237!p))
(define-fun let235!p () (Poly Int) (PConst fresh_pf7_div_q_bit5))
(define-fun let252!p () (Poly Int) (PMul let235!p let235!p))
(define-fun let233!p () (Poly Int) (PConst fresh_pf8_div_q_bit6))
(define-fun let250!p () (Poly Int) (PMul let233!p let233!p))
(define-fun let231!p () (Poly Int) (PConst fresh_pf9_div_q_bit7))
(define-fun let248!p () (Poly Int) (PMul let231!p let231!p))
(define-fun let18!p () (Poly Int) (PConst 2))
(define-fun let244!p () (Poly Int) (PMul let243!p let18!p))
(define-fun let15!p () (Poly Int) (PConst 4))
(define-fun let242!p () (Poly Int) (PMul let241!p let15!p))
(define-fun let12!p () (Poly Int) (PConst 8))
(define-fun let240!p () (Poly Int) (PMul let239!p let12!p))
(define-fun let9!p () (Poly Int) (PConst 16))
(define-fun let238!p () (Poly Int) (PMul let237!p let9!p))
(define-fun let6!p () (Poly Int) (PConst 32))
(define-fun let236!p () (Poly Int) (PMul let235!p let6!p))
(define-fun let3!p () (Poly Int) (PConst 64))
(define-fun let234!p () (Poly Int) (PMul let233!p let3!p))
(define-fun let0!p () (Poly Int) (PConst 128))
(define-fun let232!p () (Poly Int) (PMul let231!p let0!p))
(define-fun let246!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let245!p let244!p) let242!p) let240!p) let238!p) let236!p) let234!p) let232!p))
(define-fun let203!p () (Poly Int) (PConst fresh_pf0_div_q))
(define-fun let37!p () (Poly Int) (PConst fresh_pf10_div_r_bit0))
(define-fun let229!p () (Poly Int) (PMul let37!p let37!p))
(define-fun let35!p () (Poly Int) (PConst fresh_pf11_div_r_bit1))
(define-fun let227!p () (Poly Int) (PMul let35!p let35!p))
(define-fun let33!p () (Poly Int) (PConst fresh_pf12_div_r_bit2))
(define-fun let225!p () (Poly Int) (PMul let33!p let33!p))
(define-fun let31!p () (Poly Int) (PConst fresh_pf13_div_r_bit3))
(define-fun let223!p () (Poly Int) (PMul let31!p let31!p))
(define-fun let29!p () (Poly Int) (PConst fresh_pf14_div_r_bit4))
(define-fun let221!p () (Poly Int) (PMul let29!p let29!p))
(define-fun let27!p () (Poly Int) (PConst fresh_pf15_div_r_bit5))
(define-fun let219!p () (Poly Int) (PMul let27!p let27!p))
(define-fun let25!p () (Poly Int) (PConst fresh_pf16_div_r_bit6))
(define-fun let217!p () (Poly Int) (PMul let25!p let25!p))
(define-fun let23!p () (Poly Int) (PConst fresh_pf17_div_r_bit7))
(define-fun let215!p () (Poly Int) (PMul let23!p let23!p))
(define-fun let36!p () (Poly Int) (PMul let35!p let18!p))
(define-fun let34!p () (Poly Int) (PMul let33!p let15!p))
(define-fun let32!p () (Poly Int) (PMul let31!p let12!p))
(define-fun let30!p () (Poly Int) (PMul let29!p let9!p))
(define-fun let28!p () (Poly Int) (PMul let27!p let6!p))
(define-fun let26!p () (Poly Int) (PMul let25!p let3!p))
(define-fun let24!p () (Poly Int) (PMul let23!p let0!p))
(define-fun let38!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let37!p let36!p) let34!p) let32!p) let30!p) let28!p) let26!p) let24!p))
(define-fun let165!p () (Poly Int) (PConst fresh_pf1_div_r))
(define-fun let41!p () (Poly Int) (PConst b_def_1_uint))
(define-fun let212!p () (Poly Int) (PMul let203!p let41!p))
(define-fun let44!p () (Poly Int) (PConst a_def_1_uint))
(define-fun let210!p () (Poly Int) (PNeg let165!p))
(define-fun let211!p () (Poly Int) (PAdd let44!p let210!p))
(define-fun let207!p () (Poly Int) (PConst fresh_pf18_is_zero_inv))
(define-fun let95!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184258))
(define-fun let204!p () (Poly Int) (PAdd let203!p let95!p))
(define-fun let208!p () (Poly Int) (PMul let207!p let204!p))
(define-fun let159!p () (Poly Int) (PConst fresh_pf19_is_zero))
(define-fun let160!p () (Poly Int) (PNeg let159!p))
(define-fun let49!p () (Poly Int) (PConst 1))
(define-fun let161!p () (Poly Int) (PAdd let160!p let49!p))
(define-fun let205!p () (Poly Int) (PMul let159!p let204!p))
(define-fun let47!p () (Poly Int) (PConst 0))
(define-fun let182!p () (Poly Int) (PConst fresh_pf20_cmp_bit0))
(define-fun let201!p () (Poly Int) (PMul let182!p let182!p))
(define-fun let180!p () (Poly Int) (PConst fresh_pf21_cmp_bit1))
(define-fun let199!p () (Poly Int) (PMul let180!p let180!p))
(define-fun let178!p () (Poly Int) (PConst fresh_pf22_cmp_bit2))
(define-fun let197!p () (Poly Int) (PMul let178!p let178!p))
(define-fun let176!p () (Poly Int) (PConst fresh_pf23_cmp_bit3))
(define-fun let195!p () (Poly Int) (PMul let176!p let176!p))
(define-fun let174!p () (Poly Int) (PConst fresh_pf24_cmp_bit4))
(define-fun let193!p () (Poly Int) (PMul let174!p let174!p))
(define-fun let172!p () (Poly Int) (PConst fresh_pf25_cmp_bit5))
(define-fun let191!p () (Poly Int) (PMul let172!p let172!p))
(define-fun let170!p () (Poly Int) (PConst fresh_pf26_cmp_bit6))
(define-fun let189!p () (Poly Int) (PMul let170!p let170!p))
(define-fun let168!p () (Poly Int) (PConst fresh_pf27_cmp_bit7))
(define-fun let187!p () (Poly Int) (PMul let168!p let168!p))
(define-fun let158!p () (Poly Int) (PConst fresh_pf28_cmp_bit8))
(define-fun let185!p () (Poly Int) (PMul let158!p let158!p))
(define-fun let181!p () (Poly Int) (PMul let180!p let18!p))
(define-fun let179!p () (Poly Int) (PMul let178!p let15!p))
(define-fun let177!p () (Poly Int) (PMul let176!p let12!p))
(define-fun let175!p () (Poly Int) (PMul let174!p let9!p))
(define-fun let173!p () (Poly Int) (PMul let172!p let6!p))
(define-fun let171!p () (Poly Int) (PMul let170!p let3!p))
(define-fun let169!p () (Poly Int) (PMul let168!p let0!p))
(define-fun let55!p () (Poly Int) (PConst 256))
(define-fun let167!p () (Poly Int) (PMul let158!p let55!p))
(define-fun let183!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let182!p let181!p) let179!p) let177!p) let175!p) let173!p) let171!p) let169!p) let167!p))
(define-fun let164!p () (Poly Int) (PNeg let41!p))
(define-fun let166!p () (Poly Int) (PAdd (PAdd let165!p let164!p) let55!p))
(define-fun let162!p () (Poly Int) (PMul let161!p let158!p))
(define-fun let138!p () (Poly Int) (PConst fresh_pf31_div_q_bit0))
(define-fun let155!p () (Poly Int) (PMul let138!p let138!p))
(define-fun let136!p () (Poly Int) (PConst fresh_pf32_div_q_bit1))
(define-fun let153!p () (Poly Int) (PMul let136!p let136!p))
(define-fun let134!p () (Poly Int) (PConst fresh_pf33_div_q_bit2))
(define-fun let151!p () (Poly Int) (PMul let134!p let134!p))
(define-fun let132!p () (Poly Int) (PConst fresh_pf34_div_q_bit3))
(define-fun let149!p () (Poly Int) (PMul let132!p let132!p))
(define-fun let130!p () (Poly Int) (PConst fresh_pf35_div_q_bit4))
(define-fun let147!p () (Poly Int) (PMul let130!p let130!p))
(define-fun let128!p () (Poly Int) (PConst fresh_pf36_div_q_bit5))
(define-fun let145!p () (Poly Int) (PMul let128!p let128!p))
(define-fun let126!p () (Poly Int) (PConst fresh_pf37_div_q_bit6))
(define-fun let143!p () (Poly Int) (PMul let126!p let126!p))
(define-fun let124!p () (Poly Int) (PConst fresh_pf38_div_q_bit7))
(define-fun let141!p () (Poly Int) (PMul let124!p let124!p))
(define-fun let137!p () (Poly Int) (PMul let136!p let18!p))
(define-fun let135!p () (Poly Int) (PMul let134!p let15!p))
(define-fun let133!p () (Poly Int) (PMul let132!p let12!p))
(define-fun let131!p () (Poly Int) (PMul let130!p let9!p))
(define-fun let129!p () (Poly Int) (PMul let128!p let6!p))
(define-fun let127!p () (Poly Int) (PMul let126!p let3!p))
(define-fun let125!p () (Poly Int) (PMul let124!p let0!p))
(define-fun let139!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let138!p let137!p) let135!p) let133!p) let131!p) let129!p) let127!p) let125!p))
(define-fun let96!p () (Poly Int) (PConst fresh_pf29_div_q))
(define-fun let21!p () (Poly Int) (PConst fresh_pf39_div_r_bit0))
(define-fun let122!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let19!p () (Poly Int) (PConst fresh_pf40_div_r_bit1))
(define-fun let120!p () (Poly Int) (PMul let19!p let19!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf41_div_r_bit2))
(define-fun let118!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let13!p () (Poly Int) (PConst fresh_pf42_div_r_bit3))
(define-fun let116!p () (Poly Int) (PMul let13!p let13!p))
(define-fun let10!p () (Poly Int) (PConst fresh_pf43_div_r_bit4))
(define-fun let114!p () (Poly Int) (PMul let10!p let10!p))
(define-fun let7!p () (Poly Int) (PConst fresh_pf44_div_r_bit5))
(define-fun let112!p () (Poly Int) (PMul let7!p let7!p))
(define-fun let4!p () (Poly Int) (PConst fresh_pf45_div_r_bit6))
(define-fun let110!p () (Poly Int) (PMul let4!p let4!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf46_div_r_bit7))
(define-fun let108!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let20!p () (Poly Int) (PMul let19!p let18!p))
(define-fun let17!p () (Poly Int) (PMul let16!p let15!p))
(define-fun let14!p () (Poly Int) (PMul let13!p let12!p))
(define-fun let11!p () (Poly Int) (PMul let10!p let9!p))
(define-fun let8!p () (Poly Int) (PMul let7!p let6!p))
(define-fun let5!p () (Poly Int) (PMul let4!p let3!p))
(define-fun let2!p () (Poly Int) (PMul let1!p let0!p))
(define-fun let22!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let21!p let20!p) let17!p) let14!p) let11!p) let8!p) let5!p) let2!p))
(define-fun let57!p () (Poly Int) (PConst fresh_pf30_div_r))
(define-fun let40!p () (Poly Int) (PConst b_def_2_uint))
(define-fun let105!p () (Poly Int) (PMul let96!p let40!p))
(define-fun let43!p () (Poly Int) (PConst a_def_2_uint))
(define-fun let103!p () (Poly Int) (PNeg let57!p))
(define-fun let104!p () (Poly Int) (PAdd let43!p let103!p))
(define-fun let100!p () (Poly Int) (PConst fresh_pf47_is_zero_inv))
(define-fun let97!p () (Poly Int) (PAdd let96!p let95!p))
(define-fun let101!p () (Poly Int) (PMul let100!p let97!p))
(define-fun let50!p () (Poly Int) (PConst fresh_pf48_is_zero))
(define-fun let51!p () (Poly Int) (PNeg let50!p))
(define-fun let52!p () (Poly Int) (PAdd let51!p let49!p))
(define-fun let98!p () (Poly Int) (PMul let50!p let97!p))
(define-fun let74!p () (Poly Int) (PConst fresh_pf49_cmp_bit0))
(define-fun let93!p () (Poly Int) (PMul let74!p let74!p))
(define-fun let72!p () (Poly Int) (PConst fresh_pf50_cmp_bit1))
(define-fun let91!p () (Poly Int) (PMul let72!p let72!p))
(define-fun let70!p () (Poly Int) (PConst fresh_pf51_cmp_bit2))
(define-fun let89!p () (Poly Int) (PMul let70!p let70!p))
(define-fun let68!p () (Poly Int) (PConst fresh_pf52_cmp_bit3))
(define-fun let87!p () (Poly Int) (PMul let68!p let68!p))
(define-fun let66!p () (Poly Int) (PConst fresh_pf53_cmp_bit4))
(define-fun let85!p () (Poly Int) (PMul let66!p let66!p))
(define-fun let64!p () (Poly Int) (PConst fresh_pf54_cmp_bit5))
(define-fun let83!p () (Poly Int) (PMul let64!p let64!p))
(define-fun let62!p () (Poly Int) (PConst fresh_pf55_cmp_bit6))
(define-fun let81!p () (Poly Int) (PMul let62!p let62!p))
(define-fun let60!p () (Poly Int) (PConst fresh_pf56_cmp_bit7))
(define-fun let79!p () (Poly Int) (PMul let60!p let60!p))
(define-fun let48!p () (Poly Int) (PConst fresh_pf57_cmp_bit8))
(define-fun let77!p () (Poly Int) (PMul let48!p let48!p))
(define-fun let73!p () (Poly Int) (PMul let72!p let18!p))
(define-fun let71!p () (Poly Int) (PMul let70!p let15!p))
(define-fun let69!p () (Poly Int) (PMul let68!p let12!p))
(define-fun let67!p () (Poly Int) (PMul let66!p let9!p))
(define-fun let65!p () (Poly Int) (PMul let64!p let6!p))
(define-fun let63!p () (Poly Int) (PMul let62!p let3!p))
(define-fun let61!p () (Poly Int) (PMul let60!p let0!p))
(define-fun let59!p () (Poly Int) (PMul let48!p let55!p))
(define-fun let75!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let74!p let73!p) let71!p) let69!p) let67!p) let65!p) let63!p) let61!p) let59!p))
(define-fun let56!p () (Poly Int) (PNeg let40!p))
(define-fun let58!p () (Poly Int) (PAdd (PAdd let57!p let56!p) let55!p))
(define-fun let53!p () (Poly Int) (PMul let52!p let48!p))
; native part
(assert (>= fresh_pf46_div_r_bit7 0)) ; native 0
(assert (< fresh_pf46_div_r_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf45_div_r_bit6 0)) ; native 2
(assert (< fresh_pf45_div_r_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf44_div_r_bit5 0)) ; native 4
(assert (< fresh_pf44_div_r_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf43_div_r_bit4 0)) ; native 6
(assert (< fresh_pf43_div_r_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf42_div_r_bit3 0)) ; native 8
(assert (< fresh_pf42_div_r_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf41_div_r_bit2 0)) ; native 10
(assert (< fresh_pf41_div_r_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf40_div_r_bit1 0)) ; native 12
(assert (< fresh_pf40_div_r_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf39_div_r_bit0 0)) ; native 14
(assert (< fresh_pf39_div_r_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf17_div_r_bit7 0)) ; native 16
(assert (< fresh_pf17_div_r_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf16_div_r_bit6 0)) ; native 18
(assert (< fresh_pf16_div_r_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf15_div_r_bit5 0)) ; native 20
(assert (< fresh_pf15_div_r_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf14_div_r_bit4 0)) ; native 22
(assert (< fresh_pf14_div_r_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf13_div_r_bit3 0)) ; native 24
(assert (< fresh_pf13_div_r_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf12_div_r_bit2 0)) ; native 26
(assert (< fresh_pf12_div_r_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf11_div_r_bit1 0)) ; native 28
(assert (< fresh_pf11_div_r_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf10_div_r_bit0 0)) ; native 30
(assert (< fresh_pf10_div_r_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= b_def_2_uint 0)) ; native 32
(assert (< b_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= b_def_1_uint 0)) ; native 34
(assert (< b_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= a_def_2_uint 0)) ; native 36
(assert (< a_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= a_def_1_uint 0)) ; native 38
(assert (< a_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= fresh_pf57_cmp_bit8 0)) ; native 40
(assert (< fresh_pf57_cmp_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= fresh_pf48_is_zero 0)) ; native 42
(assert (< fresh_pf48_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= fresh_pf30_div_r 0)) ; native 44
(assert (< fresh_pf30_div_r 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= fresh_pf56_cmp_bit7 0)) ; native 46
(assert (< fresh_pf56_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= fresh_pf55_cmp_bit6 0)) ; native 48
(assert (< fresh_pf55_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= fresh_pf54_cmp_bit5 0)) ; native 50
(assert (< fresh_pf54_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= fresh_pf53_cmp_bit4 0)) ; native 52
(assert (< fresh_pf53_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= fresh_pf52_cmp_bit3 0)) ; native 54
(assert (< fresh_pf52_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= fresh_pf51_cmp_bit2 0)) ; native 56
(assert (< fresh_pf51_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= fresh_pf50_cmp_bit1 0)) ; native 58
(assert (< fresh_pf50_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= fresh_pf49_cmp_bit0 0)) ; native 60
(assert (< fresh_pf49_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= fresh_pf29_div_q 0)) ; native 62
(assert (< fresh_pf29_div_q 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= fresh_pf47_is_zero_inv 0)) ; native 64
(assert (< fresh_pf47_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= fresh_pf38_div_q_bit7 0)) ; native 66
(assert (< fresh_pf38_div_q_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= fresh_pf37_div_q_bit6 0)) ; native 68
(assert (< fresh_pf37_div_q_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= fresh_pf36_div_q_bit5 0)) ; native 70
(assert (< fresh_pf36_div_q_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= fresh_pf35_div_q_bit4 0)) ; native 72
(assert (< fresh_pf35_div_q_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= fresh_pf34_div_q_bit3 0)) ; native 74
(assert (< fresh_pf34_div_q_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert (>= fresh_pf33_div_q_bit2 0)) ; native 76
(assert (< fresh_pf33_div_q_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 77
(assert (>= fresh_pf32_div_q_bit1 0)) ; native 78
(assert (< fresh_pf32_div_q_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 79
(assert (>= fresh_pf31_div_q_bit0 0)) ; native 80
(assert (< fresh_pf31_div_q_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 81
(assert (>= fresh_pf28_cmp_bit8 0)) ; native 82
(assert (< fresh_pf28_cmp_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 83
(assert (>= fresh_pf19_is_zero 0)) ; native 84
(assert (< fresh_pf19_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 85
(assert (>= fresh_pf1_div_r 0)) ; native 86
(assert (< fresh_pf1_div_r 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 87
(assert (>= fresh_pf27_cmp_bit7 0)) ; native 88
(assert (< fresh_pf27_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 89
(assert (>= fresh_pf26_cmp_bit6 0)) ; native 90
(assert (< fresh_pf26_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 91
(assert (>= fresh_pf25_cmp_bit5 0)) ; native 92
(assert (< fresh_pf25_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 93
(assert (>= fresh_pf24_cmp_bit4 0)) ; native 94
(assert (< fresh_pf24_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 95
(assert (>= fresh_pf23_cmp_bit3 0)) ; native 96
(assert (< fresh_pf23_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 97
(assert (>= fresh_pf22_cmp_bit2 0)) ; native 98
(assert (< fresh_pf22_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 99
(assert (>= fresh_pf21_cmp_bit1 0)) ; native 100
(assert (< fresh_pf21_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 101
(assert (>= fresh_pf20_cmp_bit0 0)) ; native 102
(assert (< fresh_pf20_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 103
(assert (>= fresh_pf0_div_q 0)) ; native 104
(assert (< fresh_pf0_div_q 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 105
(assert (>= fresh_pf18_is_zero_inv 0)) ; native 106
(assert (< fresh_pf18_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 107
(assert (>= fresh_pf9_div_q_bit7 0)) ; native 108
(assert (< fresh_pf9_div_q_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 109
(assert (>= fresh_pf8_div_q_bit6 0)) ; native 110
(assert (< fresh_pf8_div_q_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 111
(assert (>= fresh_pf7_div_q_bit5 0)) ; native 112
(assert (< fresh_pf7_div_q_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 113
(assert (>= fresh_pf6_div_q_bit4 0)) ; native 114
(assert (< fresh_pf6_div_q_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 115
(assert (>= fresh_pf5_div_q_bit3 0)) ; native 116
(assert (< fresh_pf5_div_q_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 117
(assert (>= fresh_pf4_div_q_bit2 0)) ; native 118
(assert (< fresh_pf4_div_q_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 119
(assert (>= fresh_pf3_div_q_bit1 0)) ; native 120
(assert (< fresh_pf3_div_q_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 121
(assert (>= fresh_pf2_div_q_bit0 0)) ; native 122
(assert (< fresh_pf2_div_q_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 123
(assert let263) ; native 124
(assert let261) ; native 125
(assert let259) ; native 126
(assert let257) ; native 127
(assert let255) ; native 128
(assert let253) ; native 129
(assert let251) ; native 130
(assert let249) ; native 131
(assert let247) ; native 132
(assert let230) ; native 133
(assert let228) ; native 134
(assert let226) ; native 135
(assert let224) ; native 136
(assert let222) ; native 137
(assert let220) ; native 138
(assert let218) ; native 139
(assert let216) ; native 140
(assert let214) ; native 141
(assert let213) ; native 142
(assert let209) ; native 143
(assert let206) ; native 144
(assert let202) ; native 145
(assert let200) ; native 146
(assert let198) ; native 147
(assert let196) ; native 148
(assert let194) ; native 149
(assert let192) ; native 150
(assert let190) ; native 151
(assert let188) ; native 152
(assert let186) ; native 153
(assert let184) ; native 154
(assert let163) ; native 155
(assert let156) ; native 156
(assert let154) ; native 157
(assert let152) ; native 158
(assert let150) ; native 159
(assert let148) ; native 160
(assert let146) ; native 161
(assert let144) ; native 162
(assert let142) ; native 163
(assert let140) ; native 164
(assert let123) ; native 165
(assert let121) ; native 166
(assert let119) ; native 167
(assert let117) ; native 168
(assert let115) ; native 169
(assert let113) ; native 170
(assert let111) ; native 171
(assert let109) ; native 172
(assert let107) ; native 173
(assert let106) ; native 174
(assert let102) ; native 175
(assert let99) ; native 176
(assert let94) ; native 177
(assert let92) ; native 178
(assert let90) ; native 179
(assert let88) ; native 180
(assert let86) ; native 181
(assert let84) ; native 182
(assert let82) ; native 183
(assert let80) ; native 184
(assert let78) ; native 185
(assert let76) ; native 186
(assert let54) ; native 187
(assert let45) ; native 188
(assert let42) ; native 189
(assert (not let39)) ; native 190
; algebraic part
(assert (eqmodP1 let262!p let245!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 124
(assert (eqmodP1 let260!p let243!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 125
(assert (eqmodP1 let258!p let241!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 126
(assert (eqmodP1 let256!p let239!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 127
(assert (eqmodP1 let254!p let237!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 128
(assert (eqmodP1 let252!p let235!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 129
(assert (eqmodP1 let250!p let233!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 130
(assert (eqmodP1 let248!p let231!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 131
(assert (eqmodP1 let246!p let203!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 132
(assert (eqmodP1 let229!p let37!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 133
(assert (eqmodP1 let227!p let35!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 134
(assert (eqmodP1 let225!p let33!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 135
(assert (eqmodP1 let223!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 136
(assert (eqmodP1 let221!p let29!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 137
(assert (eqmodP1 let219!p let27!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 138
(assert (eqmodP1 let217!p let25!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 139
(assert (eqmodP1 let215!p let23!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 140
(assert (eqmodP1 let38!p let165!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 141
(assert (eqmodP1 let212!p let211!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 142
(assert (eqmodP1 let208!p let161!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 143
(assert (eqmodP1 let205!p let47!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 144
(assert (eqmodP1 let201!p let182!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 145
(assert (eqmodP1 let199!p let180!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 146
(assert (eqmodP1 let197!p let178!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 147
(assert (eqmodP1 let195!p let176!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 148
(assert (eqmodP1 let193!p let174!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 149
(assert (eqmodP1 let191!p let172!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 150
(assert (eqmodP1 let189!p let170!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 151
(assert (eqmodP1 let187!p let168!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 152
(assert (eqmodP1 let185!p let158!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 153
(assert (eqmodP1 let183!p let166!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 154
(assert (eqmodP1 let162!p let47!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 155
(assert (eqmodP1 let155!p let138!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 156
(assert (eqmodP1 let153!p let136!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 157
(assert (eqmodP1 let151!p let134!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 158
(assert (eqmodP1 let149!p let132!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 159
(assert (eqmodP1 let147!p let130!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 160
(assert (eqmodP1 let145!p let128!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 161
(assert (eqmodP1 let143!p let126!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 162
(assert (eqmodP1 let141!p let124!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 163
(assert (eqmodP1 let139!p let96!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 164
(assert (eqmodP1 let122!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 165
(assert (eqmodP1 let120!p let19!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 166
(assert (eqmodP1 let118!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 167
(assert (eqmodP1 let116!p let13!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 168
(assert (eqmodP1 let114!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 169
(assert (eqmodP1 let112!p let7!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 170
(assert (eqmodP1 let110!p let4!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 171
(assert (eqmodP1 let108!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 172
(assert (eqmodP1 let22!p let57!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 173
(assert (eqmodP1 let105!p let104!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 174
(assert (eqmodP1 let101!p let52!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 175
(assert (eqmodP1 let98!p let47!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 176
(assert (eqmodP1 let93!p let74!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 177
(assert (eqmodP1 let91!p let72!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 178
(assert (eqmodP1 let89!p let70!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 179
(assert (eqmodP1 let87!p let68!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 180
(assert (eqmodP1 let85!p let66!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 181
(assert (eqmodP1 let83!p let64!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 182
(assert (eqmodP1 let81!p let62!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 183
(assert (eqmodP1 let79!p let60!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 184
(assert (eqmodP1 let77!p let48!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 185
(assert (eqmodP1 let75!p let58!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 186
(assert (eqmodP1 let53!p let47!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 187
(assert (eqmodP1 let44!p let43!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 188
(assert (eqmodP1 let41!p let40!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 189
(assert (not (eqmodP1 let38!p let22!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 190
(check-sat)
(exit)
