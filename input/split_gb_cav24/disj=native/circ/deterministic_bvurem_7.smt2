; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvurem_7.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 60/60/60/60 disj 0/0/0/0 neg 1/1/1/1 other 112/0/112/0; selectors 0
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
(declare-fun fresh_pf41_div_r_bit6 () Int)
(declare-fun fresh_pf40_div_r_bit5 () Int)
(declare-fun fresh_pf39_div_r_bit4 () Int)
(declare-fun fresh_pf38_div_r_bit3 () Int)
(declare-fun fresh_pf37_div_r_bit2 () Int)
(declare-fun fresh_pf36_div_r_bit1 () Int)
(declare-fun fresh_pf35_div_r_bit0 () Int)
(declare-fun fresh_pf15_div_r_bit6 () Int)
(declare-fun fresh_pf14_div_r_bit5 () Int)
(declare-fun fresh_pf13_div_r_bit4 () Int)
(declare-fun fresh_pf12_div_r_bit3 () Int)
(declare-fun fresh_pf11_div_r_bit2 () Int)
(declare-fun fresh_pf10_div_r_bit1 () Int)
(declare-fun fresh_pf9_div_r_bit0 () Int)
(declare-fun b_def_2_uint () Int)
(declare-fun b_def_1_uint () Int)
(declare-fun a_def_2_uint () Int)
(declare-fun a_def_1_uint () Int)
(declare-fun fresh_pf51_cmp_bit7 () Int)
(declare-fun fresh_pf43_is_zero () Int)
(declare-fun fresh_pf27_div_r () Int)
(declare-fun fresh_pf50_cmp_bit6 () Int)
(declare-fun fresh_pf49_cmp_bit5 () Int)
(declare-fun fresh_pf48_cmp_bit4 () Int)
(declare-fun fresh_pf47_cmp_bit3 () Int)
(declare-fun fresh_pf46_cmp_bit2 () Int)
(declare-fun fresh_pf45_cmp_bit1 () Int)
(declare-fun fresh_pf44_cmp_bit0 () Int)
(declare-fun fresh_pf26_div_q () Int)
(declare-fun fresh_pf42_is_zero_inv () Int)
(declare-fun fresh_pf34_div_q_bit6 () Int)
(declare-fun fresh_pf33_div_q_bit5 () Int)
(declare-fun fresh_pf32_div_q_bit4 () Int)
(declare-fun fresh_pf31_div_q_bit3 () Int)
(declare-fun fresh_pf30_div_q_bit2 () Int)
(declare-fun fresh_pf29_div_q_bit1 () Int)
(declare-fun fresh_pf28_div_q_bit0 () Int)
(declare-fun fresh_pf25_cmp_bit7 () Int)
(declare-fun fresh_pf17_is_zero () Int)
(declare-fun fresh_pf1_div_r () Int)
(declare-fun fresh_pf24_cmp_bit6 () Int)
(declare-fun fresh_pf23_cmp_bit5 () Int)
(declare-fun fresh_pf22_cmp_bit4 () Int)
(declare-fun fresh_pf21_cmp_bit3 () Int)
(declare-fun fresh_pf20_cmp_bit2 () Int)
(declare-fun fresh_pf19_cmp_bit1 () Int)
(declare-fun fresh_pf18_cmp_bit0 () Int)
(declare-fun fresh_pf0_div_q () Int)
(declare-fun fresh_pf16_is_zero_inv () Int)
(declare-fun fresh_pf8_div_q_bit6 () Int)
(declare-fun fresh_pf7_div_q_bit5 () Int)
(declare-fun fresh_pf6_div_q_bit4 () Int)
(declare-fun fresh_pf5_div_q_bit3 () Int)
(declare-fun fresh_pf4_div_q_bit2 () Int)
(declare-fun fresh_pf3_div_q_bit1 () Int)
(declare-fun fresh_pf2_div_q_bit0 () Int)
(define-fun let0 () Int 64)
(define-fun let1 () Int fresh_pf41_div_r_bit6)
(define-fun let2 () Int (* let1 let0))
(define-fun let3 () Int 32)
(define-fun let4 () Int fresh_pf40_div_r_bit5)
(define-fun let5 () Int (* let4 let3))
(define-fun let6 () Int 16)
(define-fun let7 () Int fresh_pf39_div_r_bit4)
(define-fun let8 () Int (* let7 let6))
(define-fun let9 () Int 8)
(define-fun let10 () Int fresh_pf38_div_r_bit3)
(define-fun let11 () Int (* let10 let9))
(define-fun let12 () Int 4)
(define-fun let13 () Int fresh_pf37_div_r_bit2)
(define-fun let14 () Int (* let13 let12))
(define-fun let15 () Int 2)
(define-fun let16 () Int fresh_pf36_div_r_bit1)
(define-fun let17 () Int (* let16 let15))
(define-fun let18 () Int fresh_pf35_div_r_bit0)
(define-fun let19 () Int (+ let18 let17 let14 let11 let8 let5 let2))
(define-fun let20 () Int fresh_pf15_div_r_bit6)
(define-fun let21 () Int (* let20 let0))
(define-fun let22 () Int fresh_pf14_div_r_bit5)
(define-fun let23 () Int (* let22 let3))
(define-fun let24 () Int fresh_pf13_div_r_bit4)
(define-fun let25 () Int (* let24 let6))
(define-fun let26 () Int fresh_pf12_div_r_bit3)
(define-fun let27 () Int (* let26 let9))
(define-fun let28 () Int fresh_pf11_div_r_bit2)
(define-fun let29 () Int (* let28 let12))
(define-fun let30 () Int fresh_pf10_div_r_bit1)
(define-fun let31 () Int (* let30 let15))
(define-fun let32 () Int fresh_pf9_div_r_bit0)
(define-fun let33 () Int (+ let32 let31 let29 let27 let25 let23 let21))
(define-fun let34 () Bool (= (mod (- let33 let19) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let35 () Int b_def_2_uint)
(define-fun let36 () Int b_def_1_uint)
(define-fun let37 () Bool (= (mod (- let36 let35) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let38 () Int a_def_2_uint)
(define-fun let39 () Int a_def_1_uint)
(define-fun let40 () Bool (= (mod (- let39 let38) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Bool (and let40 let37))
(define-fun let42 () Int 0)
(define-fun let43 () Int fresh_pf51_cmp_bit7)
(define-fun let44 () Int 1)
(define-fun let45 () Int fresh_pf43_is_zero)
(define-fun let46 () Int (- let45))
(define-fun let47 () Int (+ let46 let44))
(define-fun let48 () Int (* let47 let43))
(define-fun let49 () Bool (= (mod (- let48 let42) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let50 () Int 128)
(define-fun let51 () Int (- let35))
(define-fun let52 () Int fresh_pf27_div_r)
(define-fun let53 () Int (+ let52 let51 let50))
(define-fun let54 () Int (* let43 let50))
(define-fun let55 () Int fresh_pf50_cmp_bit6)
(define-fun let56 () Int (* let55 let0))
(define-fun let57 () Int fresh_pf49_cmp_bit5)
(define-fun let58 () Int (* let57 let3))
(define-fun let59 () Int fresh_pf48_cmp_bit4)
(define-fun let60 () Int (* let59 let6))
(define-fun let61 () Int fresh_pf47_cmp_bit3)
(define-fun let62 () Int (* let61 let9))
(define-fun let63 () Int fresh_pf46_cmp_bit2)
(define-fun let64 () Int (* let63 let12))
(define-fun let65 () Int fresh_pf45_cmp_bit1)
(define-fun let66 () Int (* let65 let15))
(define-fun let67 () Int fresh_pf44_cmp_bit0)
(define-fun let68 () Int (+ let67 let66 let64 let62 let60 let58 let56 let54))
(define-fun let69 () Bool (= (mod (- let68 let53) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let70 () Int (* let43 let43))
(define-fun let71 () Bool (= (mod (- let70 let43) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let72 () Int (* let55 let55))
(define-fun let73 () Bool (= (mod (- let72 let55) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let74 () Int (* let57 let57))
(define-fun let75 () Bool (= (mod (- let74 let57) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let76 () Int (* let59 let59))
(define-fun let77 () Bool (= (mod (- let76 let59) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let78 () Int (* let61 let61))
(define-fun let79 () Bool (= (mod (- let78 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let80 () Int (* let63 let63))
(define-fun let81 () Bool (= (mod (- let80 let63) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let82 () Int (* let65 let65))
(define-fun let83 () Bool (= (mod (- let82 let65) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let84 () Int (* let67 let67))
(define-fun let85 () Bool (= (mod (- let84 let67) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let86 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184386)
(define-fun let87 () Int fresh_pf26_div_q)
(define-fun let88 () Int (+ let87 let86))
(define-fun let89 () Int (* let45 let88))
(define-fun let90 () Bool (= (mod (- let89 let42) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let91 () Int fresh_pf42_is_zero_inv)
(define-fun let92 () Int (* let91 let88))
(define-fun let93 () Bool (= (mod (- let92 let47) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let94 () Int (- let52))
(define-fun let95 () Int (+ let38 let94))
(define-fun let96 () Int (* let87 let35))
(define-fun let97 () Bool (= (mod (- let96 let95) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let98 () Bool (= (mod (- let19 let52) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let99 () Int (* let1 let1))
(define-fun let100 () Bool (= (mod (- let99 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let101 () Int (* let4 let4))
(define-fun let102 () Bool (= (mod (- let101 let4) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let103 () Int (* let7 let7))
(define-fun let104 () Bool (= (mod (- let103 let7) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let105 () Int (* let10 let10))
(define-fun let106 () Bool (= (mod (- let105 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let107 () Int (* let13 let13))
(define-fun let108 () Bool (= (mod (- let107 let13) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let109 () Int (* let16 let16))
(define-fun let110 () Bool (= (mod (- let109 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let111 () Int (* let18 let18))
(define-fun let112 () Bool (= (mod (- let111 let18) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let113 () Int fresh_pf34_div_q_bit6)
(define-fun let114 () Int (* let113 let0))
(define-fun let115 () Int fresh_pf33_div_q_bit5)
(define-fun let116 () Int (* let115 let3))
(define-fun let117 () Int fresh_pf32_div_q_bit4)
(define-fun let118 () Int (* let117 let6))
(define-fun let119 () Int fresh_pf31_div_q_bit3)
(define-fun let120 () Int (* let119 let9))
(define-fun let121 () Int fresh_pf30_div_q_bit2)
(define-fun let122 () Int (* let121 let12))
(define-fun let123 () Int fresh_pf29_div_q_bit1)
(define-fun let124 () Int (* let123 let15))
(define-fun let125 () Int fresh_pf28_div_q_bit0)
(define-fun let126 () Int (+ let125 let124 let122 let120 let118 let116 let114))
(define-fun let127 () Bool (= (mod (- let126 let87) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let128 () Int (* let113 let113))
(define-fun let129 () Bool (= (mod (- let128 let113) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let130 () Int (* let115 let115))
(define-fun let131 () Bool (= (mod (- let130 let115) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let132 () Int (* let117 let117))
(define-fun let133 () Bool (= (mod (- let132 let117) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let134 () Int (* let119 let119))
(define-fun let135 () Bool (= (mod (- let134 let119) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let136 () Int (* let121 let121))
(define-fun let137 () Bool (= (mod (- let136 let121) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let138 () Int (* let123 let123))
(define-fun let139 () Bool (= (mod (- let138 let123) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let140 () Int (* let125 let125))
(define-fun let141 () Bool (= (mod (- let140 let125) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let142 () Bool (and let141 let139 let137 let135 let133 let131 let129 let127 let112 let110 let108 let106 let104 let102 let100 let98 let97 let93 let90 let85 let83 let81 let79 let77 let75 let73 let71 let69 let49))
(define-fun let143 () Int fresh_pf25_cmp_bit7)
(define-fun let144 () Int fresh_pf17_is_zero)
(define-fun let145 () Int (- let144))
(define-fun let146 () Int (+ let145 let44))
(define-fun let147 () Int (* let146 let143))
(define-fun let148 () Bool (= (mod (- let147 let42) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let149 () Int (- let36))
(define-fun let150 () Int fresh_pf1_div_r)
(define-fun let151 () Int (+ let150 let149 let50))
(define-fun let152 () Int (* let143 let50))
(define-fun let153 () Int fresh_pf24_cmp_bit6)
(define-fun let154 () Int (* let153 let0))
(define-fun let155 () Int fresh_pf23_cmp_bit5)
(define-fun let156 () Int (* let155 let3))
(define-fun let157 () Int fresh_pf22_cmp_bit4)
(define-fun let158 () Int (* let157 let6))
(define-fun let159 () Int fresh_pf21_cmp_bit3)
(define-fun let160 () Int (* let159 let9))
(define-fun let161 () Int fresh_pf20_cmp_bit2)
(define-fun let162 () Int (* let161 let12))
(define-fun let163 () Int fresh_pf19_cmp_bit1)
(define-fun let164 () Int (* let163 let15))
(define-fun let165 () Int fresh_pf18_cmp_bit0)
(define-fun let166 () Int (+ let165 let164 let162 let160 let158 let156 let154 let152))
(define-fun let167 () Bool (= (mod (- let166 let151) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let168 () Int (* let143 let143))
(define-fun let169 () Bool (= (mod (- let168 let143) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let170 () Int (* let153 let153))
(define-fun let171 () Bool (= (mod (- let170 let153) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let172 () Int (* let155 let155))
(define-fun let173 () Bool (= (mod (- let172 let155) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let174 () Int (* let157 let157))
(define-fun let175 () Bool (= (mod (- let174 let157) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let176 () Int (* let159 let159))
(define-fun let177 () Bool (= (mod (- let176 let159) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let178 () Int (* let161 let161))
(define-fun let179 () Bool (= (mod (- let178 let161) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let180 () Int (* let163 let163))
(define-fun let181 () Bool (= (mod (- let180 let163) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let182 () Int (* let165 let165))
(define-fun let183 () Bool (= (mod (- let182 let165) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let184 () Int fresh_pf0_div_q)
(define-fun let185 () Int (+ let184 let86))
(define-fun let186 () Int (* let144 let185))
(define-fun let187 () Bool (= (mod (- let186 let42) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let188 () Int fresh_pf16_is_zero_inv)
(define-fun let189 () Int (* let188 let185))
(define-fun let190 () Bool (= (mod (- let189 let146) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let191 () Int (- let150))
(define-fun let192 () Int (+ let39 let191))
(define-fun let193 () Int (* let184 let36))
(define-fun let194 () Bool (= (mod (- let193 let192) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let195 () Bool (= (mod (- let33 let150) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let196 () Int (* let20 let20))
(define-fun let197 () Bool (= (mod (- let196 let20) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let198 () Int (* let22 let22))
(define-fun let199 () Bool (= (mod (- let198 let22) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let200 () Int (* let24 let24))
(define-fun let201 () Bool (= (mod (- let200 let24) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let202 () Int (* let26 let26))
(define-fun let203 () Bool (= (mod (- let202 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let204 () Int (* let28 let28))
(define-fun let205 () Bool (= (mod (- let204 let28) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let206 () Int (* let30 let30))
(define-fun let207 () Bool (= (mod (- let206 let30) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let208 () Int (* let32 let32))
(define-fun let209 () Bool (= (mod (- let208 let32) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let210 () Int fresh_pf8_div_q_bit6)
(define-fun let211 () Int (* let210 let0))
(define-fun let212 () Int fresh_pf7_div_q_bit5)
(define-fun let213 () Int (* let212 let3))
(define-fun let214 () Int fresh_pf6_div_q_bit4)
(define-fun let215 () Int (* let214 let6))
(define-fun let216 () Int fresh_pf5_div_q_bit3)
(define-fun let217 () Int (* let216 let9))
(define-fun let218 () Int fresh_pf4_div_q_bit2)
(define-fun let219 () Int (* let218 let12))
(define-fun let220 () Int fresh_pf3_div_q_bit1)
(define-fun let221 () Int (* let220 let15))
(define-fun let222 () Int fresh_pf2_div_q_bit0)
(define-fun let223 () Int (+ let222 let221 let219 let217 let215 let213 let211))
(define-fun let224 () Bool (= (mod (- let223 let184) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let225 () Int (* let210 let210))
(define-fun let226 () Bool (= (mod (- let225 let210) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let227 () Int (* let212 let212))
(define-fun let228 () Bool (= (mod (- let227 let212) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let229 () Int (* let214 let214))
(define-fun let230 () Bool (= (mod (- let229 let214) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let231 () Int (* let216 let216))
(define-fun let232 () Bool (= (mod (- let231 let216) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let233 () Int (* let218 let218))
(define-fun let234 () Bool (= (mod (- let233 let218) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let235 () Int (* let220 let220))
(define-fun let236 () Bool (= (mod (- let235 let220) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let237 () Int (* let222 let222))
(define-fun let238 () Bool (= (mod (- let237 let222) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let239 () Bool (and let238 let236 let234 let232 let230 let228 let226 let224 let209 let207 let205 let203 let201 let199 let197 let195 let194 let190 let187 let183 let181 let179 let177 let175 let173 let171 let169 let167 let148))
(define-fun let240 () Bool (and let239 let142 let41))
(define-fun let241 () Bool (=> let240 let34))
(define-fun let242 () Bool (not let241))
(define-fun let222!p () (Poly Int) (PConst fresh_pf2_div_q_bit0))
(define-fun let237!p () (Poly Int) (PMul let222!p let222!p))
(define-fun let220!p () (Poly Int) (PConst fresh_pf3_div_q_bit1))
(define-fun let235!p () (Poly Int) (PMul let220!p let220!p))
(define-fun let218!p () (Poly Int) (PConst fresh_pf4_div_q_bit2))
(define-fun let233!p () (Poly Int) (PMul let218!p let218!p))
(define-fun let216!p () (Poly Int) (PConst fresh_pf5_div_q_bit3))
(define-fun let231!p () (Poly Int) (PMul let216!p let216!p))
(define-fun let214!p () (Poly Int) (PConst fresh_pf6_div_q_bit4))
(define-fun let229!p () (Poly Int) (PMul let214!p let214!p))
(define-fun let212!p () (Poly Int) (PConst fresh_pf7_div_q_bit5))
(define-fun let227!p () (Poly Int) (PMul let212!p let212!p))
(define-fun let210!p () (Poly Int) (PConst fresh_pf8_div_q_bit6))
(define-fun let225!p () (Poly Int) (PMul let210!p let210!p))
(define-fun let15!p () (Poly Int) (PConst 2))
(define-fun let221!p () (Poly Int) (PMul let220!p let15!p))
(define-fun let12!p () (Poly Int) (PConst 4))
(define-fun let219!p () (Poly Int) (PMul let218!p let12!p))
(define-fun let9!p () (Poly Int) (PConst 8))
(define-fun let217!p () (Poly Int) (PMul let216!p let9!p))
(define-fun let6!p () (Poly Int) (PConst 16))
(define-fun let215!p () (Poly Int) (PMul let214!p let6!p))
(define-fun let3!p () (Poly Int) (PConst 32))
(define-fun let213!p () (Poly Int) (PMul let212!p let3!p))
(define-fun let0!p () (Poly Int) (PConst 64))
(define-fun let211!p () (Poly Int) (PMul let210!p let0!p))
(define-fun let223!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let222!p let221!p) let219!p) let217!p) let215!p) let213!p) let211!p))
(define-fun let184!p () (Poly Int) (PConst fresh_pf0_div_q))
(define-fun let32!p () (Poly Int) (PConst fresh_pf9_div_r_bit0))
(define-fun let208!p () (Poly Int) (PMul let32!p let32!p))
(define-fun let30!p () (Poly Int) (PConst fresh_pf10_div_r_bit1))
(define-fun let206!p () (Poly Int) (PMul let30!p let30!p))
(define-fun let28!p () (Poly Int) (PConst fresh_pf11_div_r_bit2))
(define-fun let204!p () (Poly Int) (PMul let28!p let28!p))
(define-fun let26!p () (Poly Int) (PConst fresh_pf12_div_r_bit3))
(define-fun let202!p () (Poly Int) (PMul let26!p let26!p))
(define-fun let24!p () (Poly Int) (PConst fresh_pf13_div_r_bit4))
(define-fun let200!p () (Poly Int) (PMul let24!p let24!p))
(define-fun let22!p () (Poly Int) (PConst fresh_pf14_div_r_bit5))
(define-fun let198!p () (Poly Int) (PMul let22!p let22!p))
(define-fun let20!p () (Poly Int) (PConst fresh_pf15_div_r_bit6))
(define-fun let196!p () (Poly Int) (PMul let20!p let20!p))
(define-fun let31!p () (Poly Int) (PMul let30!p let15!p))
(define-fun let29!p () (Poly Int) (PMul let28!p let12!p))
(define-fun let27!p () (Poly Int) (PMul let26!p let9!p))
(define-fun let25!p () (Poly Int) (PMul let24!p let6!p))
(define-fun let23!p () (Poly Int) (PMul let22!p let3!p))
(define-fun let21!p () (Poly Int) (PMul let20!p let0!p))
(define-fun let33!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let32!p let31!p) let29!p) let27!p) let25!p) let23!p) let21!p))
(define-fun let150!p () (Poly Int) (PConst fresh_pf1_div_r))
(define-fun let36!p () (Poly Int) (PConst b_def_1_uint))
(define-fun let193!p () (Poly Int) (PMul let184!p let36!p))
(define-fun let39!p () (Poly Int) (PConst a_def_1_uint))
(define-fun let191!p () (Poly Int) (PNeg let150!p))
(define-fun let192!p () (Poly Int) (PAdd let39!p let191!p))
(define-fun let188!p () (Poly Int) (PConst fresh_pf16_is_zero_inv))
(define-fun let86!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184386))
(define-fun let185!p () (Poly Int) (PAdd let184!p let86!p))
(define-fun let189!p () (Poly Int) (PMul let188!p let185!p))
(define-fun let144!p () (Poly Int) (PConst fresh_pf17_is_zero))
(define-fun let145!p () (Poly Int) (PNeg let144!p))
(define-fun let44!p () (Poly Int) (PConst 1))
(define-fun let146!p () (Poly Int) (PAdd let145!p let44!p))
(define-fun let186!p () (Poly Int) (PMul let144!p let185!p))
(define-fun let42!p () (Poly Int) (PConst 0))
(define-fun let165!p () (Poly Int) (PConst fresh_pf18_cmp_bit0))
(define-fun let182!p () (Poly Int) (PMul let165!p let165!p))
(define-fun let163!p () (Poly Int) (PConst fresh_pf19_cmp_bit1))
(define-fun let180!p () (Poly Int) (PMul let163!p let163!p))
(define-fun let161!p () (Poly Int) (PConst fresh_pf20_cmp_bit2))
(define-fun let178!p () (Poly Int) (PMul let161!p let161!p))
(define-fun let159!p () (Poly Int) (PConst fresh_pf21_cmp_bit3))
(define-fun let176!p () (Poly Int) (PMul let159!p let159!p))
(define-fun let157!p () (Poly Int) (PConst fresh_pf22_cmp_bit4))
(define-fun let174!p () (Poly Int) (PMul let157!p let157!p))
(define-fun let155!p () (Poly Int) (PConst fresh_pf23_cmp_bit5))
(define-fun let172!p () (Poly Int) (PMul let155!p let155!p))
(define-fun let153!p () (Poly Int) (PConst fresh_pf24_cmp_bit6))
(define-fun let170!p () (Poly Int) (PMul let153!p let153!p))
(define-fun let143!p () (Poly Int) (PConst fresh_pf25_cmp_bit7))
(define-fun let168!p () (Poly Int) (PMul let143!p let143!p))
(define-fun let164!p () (Poly Int) (PMul let163!p let15!p))
(define-fun let162!p () (Poly Int) (PMul let161!p let12!p))
(define-fun let160!p () (Poly Int) (PMul let159!p let9!p))
(define-fun let158!p () (Poly Int) (PMul let157!p let6!p))
(define-fun let156!p () (Poly Int) (PMul let155!p let3!p))
(define-fun let154!p () (Poly Int) (PMul let153!p let0!p))
(define-fun let50!p () (Poly Int) (PConst 128))
(define-fun let152!p () (Poly Int) (PMul let143!p let50!p))
(define-fun let166!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let165!p let164!p) let162!p) let160!p) let158!p) let156!p) let154!p) let152!p))
(define-fun let149!p () (Poly Int) (PNeg let36!p))
(define-fun let151!p () (Poly Int) (PAdd (PAdd let150!p let149!p) let50!p))
(define-fun let147!p () (Poly Int) (PMul let146!p let143!p))
(define-fun let125!p () (Poly Int) (PConst fresh_pf28_div_q_bit0))
(define-fun let140!p () (Poly Int) (PMul let125!p let125!p))
(define-fun let123!p () (Poly Int) (PConst fresh_pf29_div_q_bit1))
(define-fun let138!p () (Poly Int) (PMul let123!p let123!p))
(define-fun let121!p () (Poly Int) (PConst fresh_pf30_div_q_bit2))
(define-fun let136!p () (Poly Int) (PMul let121!p let121!p))
(define-fun let119!p () (Poly Int) (PConst fresh_pf31_div_q_bit3))
(define-fun let134!p () (Poly Int) (PMul let119!p let119!p))
(define-fun let117!p () (Poly Int) (PConst fresh_pf32_div_q_bit4))
(define-fun let132!p () (Poly Int) (PMul let117!p let117!p))
(define-fun let115!p () (Poly Int) (PConst fresh_pf33_div_q_bit5))
(define-fun let130!p () (Poly Int) (PMul let115!p let115!p))
(define-fun let113!p () (Poly Int) (PConst fresh_pf34_div_q_bit6))
(define-fun let128!p () (Poly Int) (PMul let113!p let113!p))
(define-fun let124!p () (Poly Int) (PMul let123!p let15!p))
(define-fun let122!p () (Poly Int) (PMul let121!p let12!p))
(define-fun let120!p () (Poly Int) (PMul let119!p let9!p))
(define-fun let118!p () (Poly Int) (PMul let117!p let6!p))
(define-fun let116!p () (Poly Int) (PMul let115!p let3!p))
(define-fun let114!p () (Poly Int) (PMul let113!p let0!p))
(define-fun let126!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let125!p let124!p) let122!p) let120!p) let118!p) let116!p) let114!p))
(define-fun let87!p () (Poly Int) (PConst fresh_pf26_div_q))
(define-fun let18!p () (Poly Int) (PConst fresh_pf35_div_r_bit0))
(define-fun let111!p () (Poly Int) (PMul let18!p let18!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf36_div_r_bit1))
(define-fun let109!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let13!p () (Poly Int) (PConst fresh_pf37_div_r_bit2))
(define-fun let107!p () (Poly Int) (PMul let13!p let13!p))
(define-fun let10!p () (Poly Int) (PConst fresh_pf38_div_r_bit3))
(define-fun let105!p () (Poly Int) (PMul let10!p let10!p))
(define-fun let7!p () (Poly Int) (PConst fresh_pf39_div_r_bit4))
(define-fun let103!p () (Poly Int) (PMul let7!p let7!p))
(define-fun let4!p () (Poly Int) (PConst fresh_pf40_div_r_bit5))
(define-fun let101!p () (Poly Int) (PMul let4!p let4!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf41_div_r_bit6))
(define-fun let99!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let17!p () (Poly Int) (PMul let16!p let15!p))
(define-fun let14!p () (Poly Int) (PMul let13!p let12!p))
(define-fun let11!p () (Poly Int) (PMul let10!p let9!p))
(define-fun let8!p () (Poly Int) (PMul let7!p let6!p))
(define-fun let5!p () (Poly Int) (PMul let4!p let3!p))
(define-fun let2!p () (Poly Int) (PMul let1!p let0!p))
(define-fun let19!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let18!p let17!p) let14!p) let11!p) let8!p) let5!p) let2!p))
(define-fun let52!p () (Poly Int) (PConst fresh_pf27_div_r))
(define-fun let35!p () (Poly Int) (PConst b_def_2_uint))
(define-fun let96!p () (Poly Int) (PMul let87!p let35!p))
(define-fun let38!p () (Poly Int) (PConst a_def_2_uint))
(define-fun let94!p () (Poly Int) (PNeg let52!p))
(define-fun let95!p () (Poly Int) (PAdd let38!p let94!p))
(define-fun let91!p () (Poly Int) (PConst fresh_pf42_is_zero_inv))
(define-fun let88!p () (Poly Int) (PAdd let87!p let86!p))
(define-fun let92!p () (Poly Int) (PMul let91!p let88!p))
(define-fun let45!p () (Poly Int) (PConst fresh_pf43_is_zero))
(define-fun let46!p () (Poly Int) (PNeg let45!p))
(define-fun let47!p () (Poly Int) (PAdd let46!p let44!p))
(define-fun let89!p () (Poly Int) (PMul let45!p let88!p))
(define-fun let67!p () (Poly Int) (PConst fresh_pf44_cmp_bit0))
(define-fun let84!p () (Poly Int) (PMul let67!p let67!p))
(define-fun let65!p () (Poly Int) (PConst fresh_pf45_cmp_bit1))
(define-fun let82!p () (Poly Int) (PMul let65!p let65!p))
(define-fun let63!p () (Poly Int) (PConst fresh_pf46_cmp_bit2))
(define-fun let80!p () (Poly Int) (PMul let63!p let63!p))
(define-fun let61!p () (Poly Int) (PConst fresh_pf47_cmp_bit3))
(define-fun let78!p () (Poly Int) (PMul let61!p let61!p))
(define-fun let59!p () (Poly Int) (PConst fresh_pf48_cmp_bit4))
(define-fun let76!p () (Poly Int) (PMul let59!p let59!p))
(define-fun let57!p () (Poly Int) (PConst fresh_pf49_cmp_bit5))
(define-fun let74!p () (Poly Int) (PMul let57!p let57!p))
(define-fun let55!p () (Poly Int) (PConst fresh_pf50_cmp_bit6))
(define-fun let72!p () (Poly Int) (PMul let55!p let55!p))
(define-fun let43!p () (Poly Int) (PConst fresh_pf51_cmp_bit7))
(define-fun let70!p () (Poly Int) (PMul let43!p let43!p))
(define-fun let66!p () (Poly Int) (PMul let65!p let15!p))
(define-fun let64!p () (Poly Int) (PMul let63!p let12!p))
(define-fun let62!p () (Poly Int) (PMul let61!p let9!p))
(define-fun let60!p () (Poly Int) (PMul let59!p let6!p))
(define-fun let58!p () (Poly Int) (PMul let57!p let3!p))
(define-fun let56!p () (Poly Int) (PMul let55!p let0!p))
(define-fun let54!p () (Poly Int) (PMul let43!p let50!p))
(define-fun let68!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let67!p let66!p) let64!p) let62!p) let60!p) let58!p) let56!p) let54!p))
(define-fun let51!p () (Poly Int) (PNeg let35!p))
(define-fun let53!p () (Poly Int) (PAdd (PAdd let52!p let51!p) let50!p))
(define-fun let48!p () (Poly Int) (PMul let47!p let43!p))
; native part
(assert (>= fresh_pf41_div_r_bit6 0)) ; native 0
(assert (< fresh_pf41_div_r_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf40_div_r_bit5 0)) ; native 2
(assert (< fresh_pf40_div_r_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf39_div_r_bit4 0)) ; native 4
(assert (< fresh_pf39_div_r_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf38_div_r_bit3 0)) ; native 6
(assert (< fresh_pf38_div_r_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf37_div_r_bit2 0)) ; native 8
(assert (< fresh_pf37_div_r_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf36_div_r_bit1 0)) ; native 10
(assert (< fresh_pf36_div_r_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf35_div_r_bit0 0)) ; native 12
(assert (< fresh_pf35_div_r_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf15_div_r_bit6 0)) ; native 14
(assert (< fresh_pf15_div_r_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf14_div_r_bit5 0)) ; native 16
(assert (< fresh_pf14_div_r_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf13_div_r_bit4 0)) ; native 18
(assert (< fresh_pf13_div_r_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf12_div_r_bit3 0)) ; native 20
(assert (< fresh_pf12_div_r_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf11_div_r_bit2 0)) ; native 22
(assert (< fresh_pf11_div_r_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf10_div_r_bit1 0)) ; native 24
(assert (< fresh_pf10_div_r_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf9_div_r_bit0 0)) ; native 26
(assert (< fresh_pf9_div_r_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= b_def_2_uint 0)) ; native 28
(assert (< b_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= b_def_1_uint 0)) ; native 30
(assert (< b_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= a_def_2_uint 0)) ; native 32
(assert (< a_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= a_def_1_uint 0)) ; native 34
(assert (< a_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf51_cmp_bit7 0)) ; native 36
(assert (< fresh_pf51_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf43_is_zero 0)) ; native 38
(assert (< fresh_pf43_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= fresh_pf27_div_r 0)) ; native 40
(assert (< fresh_pf27_div_r 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= fresh_pf50_cmp_bit6 0)) ; native 42
(assert (< fresh_pf50_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= fresh_pf49_cmp_bit5 0)) ; native 44
(assert (< fresh_pf49_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= fresh_pf48_cmp_bit4 0)) ; native 46
(assert (< fresh_pf48_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= fresh_pf47_cmp_bit3 0)) ; native 48
(assert (< fresh_pf47_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= fresh_pf46_cmp_bit2 0)) ; native 50
(assert (< fresh_pf46_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= fresh_pf45_cmp_bit1 0)) ; native 52
(assert (< fresh_pf45_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= fresh_pf44_cmp_bit0 0)) ; native 54
(assert (< fresh_pf44_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= fresh_pf26_div_q 0)) ; native 56
(assert (< fresh_pf26_div_q 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= fresh_pf42_is_zero_inv 0)) ; native 58
(assert (< fresh_pf42_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= fresh_pf34_div_q_bit6 0)) ; native 60
(assert (< fresh_pf34_div_q_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= fresh_pf33_div_q_bit5 0)) ; native 62
(assert (< fresh_pf33_div_q_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= fresh_pf32_div_q_bit4 0)) ; native 64
(assert (< fresh_pf32_div_q_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= fresh_pf31_div_q_bit3 0)) ; native 66
(assert (< fresh_pf31_div_q_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= fresh_pf30_div_q_bit2 0)) ; native 68
(assert (< fresh_pf30_div_q_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= fresh_pf29_div_q_bit1 0)) ; native 70
(assert (< fresh_pf29_div_q_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= fresh_pf28_div_q_bit0 0)) ; native 72
(assert (< fresh_pf28_div_q_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= fresh_pf25_cmp_bit7 0)) ; native 74
(assert (< fresh_pf25_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert (>= fresh_pf17_is_zero 0)) ; native 76
(assert (< fresh_pf17_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 77
(assert (>= fresh_pf1_div_r 0)) ; native 78
(assert (< fresh_pf1_div_r 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 79
(assert (>= fresh_pf24_cmp_bit6 0)) ; native 80
(assert (< fresh_pf24_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 81
(assert (>= fresh_pf23_cmp_bit5 0)) ; native 82
(assert (< fresh_pf23_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 83
(assert (>= fresh_pf22_cmp_bit4 0)) ; native 84
(assert (< fresh_pf22_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 85
(assert (>= fresh_pf21_cmp_bit3 0)) ; native 86
(assert (< fresh_pf21_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 87
(assert (>= fresh_pf20_cmp_bit2 0)) ; native 88
(assert (< fresh_pf20_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 89
(assert (>= fresh_pf19_cmp_bit1 0)) ; native 90
(assert (< fresh_pf19_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 91
(assert (>= fresh_pf18_cmp_bit0 0)) ; native 92
(assert (< fresh_pf18_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 93
(assert (>= fresh_pf0_div_q 0)) ; native 94
(assert (< fresh_pf0_div_q 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 95
(assert (>= fresh_pf16_is_zero_inv 0)) ; native 96
(assert (< fresh_pf16_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 97
(assert (>= fresh_pf8_div_q_bit6 0)) ; native 98
(assert (< fresh_pf8_div_q_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 99
(assert (>= fresh_pf7_div_q_bit5 0)) ; native 100
(assert (< fresh_pf7_div_q_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 101
(assert (>= fresh_pf6_div_q_bit4 0)) ; native 102
(assert (< fresh_pf6_div_q_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 103
(assert (>= fresh_pf5_div_q_bit3 0)) ; native 104
(assert (< fresh_pf5_div_q_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 105
(assert (>= fresh_pf4_div_q_bit2 0)) ; native 106
(assert (< fresh_pf4_div_q_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 107
(assert (>= fresh_pf3_div_q_bit1 0)) ; native 108
(assert (< fresh_pf3_div_q_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 109
(assert (>= fresh_pf2_div_q_bit0 0)) ; native 110
(assert (< fresh_pf2_div_q_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 111
(assert let238) ; native 112
(assert let236) ; native 113
(assert let234) ; native 114
(assert let232) ; native 115
(assert let230) ; native 116
(assert let228) ; native 117
(assert let226) ; native 118
(assert let224) ; native 119
(assert let209) ; native 120
(assert let207) ; native 121
(assert let205) ; native 122
(assert let203) ; native 123
(assert let201) ; native 124
(assert let199) ; native 125
(assert let197) ; native 126
(assert let195) ; native 127
(assert let194) ; native 128
(assert let190) ; native 129
(assert let187) ; native 130
(assert let183) ; native 131
(assert let181) ; native 132
(assert let179) ; native 133
(assert let177) ; native 134
(assert let175) ; native 135
(assert let173) ; native 136
(assert let171) ; native 137
(assert let169) ; native 138
(assert let167) ; native 139
(assert let148) ; native 140
(assert let141) ; native 141
(assert let139) ; native 142
(assert let137) ; native 143
(assert let135) ; native 144
(assert let133) ; native 145
(assert let131) ; native 146
(assert let129) ; native 147
(assert let127) ; native 148
(assert let112) ; native 149
(assert let110) ; native 150
(assert let108) ; native 151
(assert let106) ; native 152
(assert let104) ; native 153
(assert let102) ; native 154
(assert let100) ; native 155
(assert let98) ; native 156
(assert let97) ; native 157
(assert let93) ; native 158
(assert let90) ; native 159
(assert let85) ; native 160
(assert let83) ; native 161
(assert let81) ; native 162
(assert let79) ; native 163
(assert let77) ; native 164
(assert let75) ; native 165
(assert let73) ; native 166
(assert let71) ; native 167
(assert let69) ; native 168
(assert let49) ; native 169
(assert let40) ; native 170
(assert let37) ; native 171
(assert (not let34)) ; native 172
; algebraic part
(assert (eqmodP1 let237!p let222!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 112
(assert (eqmodP1 let235!p let220!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 113
(assert (eqmodP1 let233!p let218!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 114
(assert (eqmodP1 let231!p let216!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 115
(assert (eqmodP1 let229!p let214!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 116
(assert (eqmodP1 let227!p let212!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 117
(assert (eqmodP1 let225!p let210!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 118
(assert (eqmodP1 let223!p let184!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 119
(assert (eqmodP1 let208!p let32!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 120
(assert (eqmodP1 let206!p let30!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 121
(assert (eqmodP1 let204!p let28!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 122
(assert (eqmodP1 let202!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 123
(assert (eqmodP1 let200!p let24!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 124
(assert (eqmodP1 let198!p let22!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 125
(assert (eqmodP1 let196!p let20!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 126
(assert (eqmodP1 let33!p let150!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 127
(assert (eqmodP1 let193!p let192!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 128
(assert (eqmodP1 let189!p let146!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 129
(assert (eqmodP1 let186!p let42!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 130
(assert (eqmodP1 let182!p let165!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 131
(assert (eqmodP1 let180!p let163!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 132
(assert (eqmodP1 let178!p let161!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 133
(assert (eqmodP1 let176!p let159!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 134
(assert (eqmodP1 let174!p let157!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 135
(assert (eqmodP1 let172!p let155!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 136
(assert (eqmodP1 let170!p let153!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 137
(assert (eqmodP1 let168!p let143!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 138
(assert (eqmodP1 let166!p let151!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 139
(assert (eqmodP1 let147!p let42!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 140
(assert (eqmodP1 let140!p let125!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 141
(assert (eqmodP1 let138!p let123!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 142
(assert (eqmodP1 let136!p let121!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 143
(assert (eqmodP1 let134!p let119!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 144
(assert (eqmodP1 let132!p let117!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 145
(assert (eqmodP1 let130!p let115!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 146
(assert (eqmodP1 let128!p let113!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 147
(assert (eqmodP1 let126!p let87!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 148
(assert (eqmodP1 let111!p let18!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 149
(assert (eqmodP1 let109!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 150
(assert (eqmodP1 let107!p let13!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 151
(assert (eqmodP1 let105!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 152
(assert (eqmodP1 let103!p let7!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 153
(assert (eqmodP1 let101!p let4!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 154
(assert (eqmodP1 let99!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 155
(assert (eqmodP1 let19!p let52!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 156
(assert (eqmodP1 let96!p let95!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 157
(assert (eqmodP1 let92!p let47!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 158
(assert (eqmodP1 let89!p let42!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 159
(assert (eqmodP1 let84!p let67!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 160
(assert (eqmodP1 let82!p let65!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 161
(assert (eqmodP1 let80!p let63!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 162
(assert (eqmodP1 let78!p let61!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 163
(assert (eqmodP1 let76!p let59!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 164
(assert (eqmodP1 let74!p let57!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 165
(assert (eqmodP1 let72!p let55!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 166
(assert (eqmodP1 let70!p let43!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 167
(assert (eqmodP1 let68!p let53!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 168
(assert (eqmodP1 let48!p let42!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 169
(assert (eqmodP1 let39!p let38!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 170
(assert (eqmodP1 let36!p let35!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 171
(assert (not (eqmodP1 let33!p let19!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 172
(check-sat)
(exit)
