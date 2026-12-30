; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvudiv_9.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 72/72/72/72 disj 0/0/0/0 neg 1/1/1/1 other 136/0/136/0; selectors 0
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
(declare-fun fresh_pf42_div_q_bit8 () Int)
(declare-fun fresh_pf41_div_q_bit7 () Int)
(declare-fun fresh_pf40_div_q_bit6 () Int)
(declare-fun fresh_pf39_div_q_bit5 () Int)
(declare-fun fresh_pf38_div_q_bit4 () Int)
(declare-fun fresh_pf37_div_q_bit3 () Int)
(declare-fun fresh_pf36_div_q_bit2 () Int)
(declare-fun fresh_pf35_div_q_bit1 () Int)
(declare-fun fresh_pf34_div_q_bit0 () Int)
(declare-fun fresh_pf10_div_q_bit8 () Int)
(declare-fun fresh_pf9_div_q_bit7 () Int)
(declare-fun fresh_pf8_div_q_bit6 () Int)
(declare-fun fresh_pf7_div_q_bit5 () Int)
(declare-fun fresh_pf6_div_q_bit4 () Int)
(declare-fun fresh_pf5_div_q_bit3 () Int)
(declare-fun fresh_pf4_div_q_bit2 () Int)
(declare-fun fresh_pf3_div_q_bit1 () Int)
(declare-fun fresh_pf2_div_q_bit0 () Int)
(declare-fun b_def_2_uint () Int)
(declare-fun b_def_1_uint () Int)
(declare-fun a_def_2_uint () Int)
(declare-fun a_def_1_uint () Int)
(declare-fun fresh_pf63_cmp_bit9 () Int)
(declare-fun fresh_pf53_is_zero () Int)
(declare-fun fresh_pf33_div_r () Int)
(declare-fun fresh_pf62_cmp_bit8 () Int)
(declare-fun fresh_pf61_cmp_bit7 () Int)
(declare-fun fresh_pf60_cmp_bit6 () Int)
(declare-fun fresh_pf59_cmp_bit5 () Int)
(declare-fun fresh_pf58_cmp_bit4 () Int)
(declare-fun fresh_pf57_cmp_bit3 () Int)
(declare-fun fresh_pf56_cmp_bit2 () Int)
(declare-fun fresh_pf55_cmp_bit1 () Int)
(declare-fun fresh_pf54_cmp_bit0 () Int)
(declare-fun fresh_pf32_div_q () Int)
(declare-fun fresh_pf52_is_zero_inv () Int)
(declare-fun fresh_pf51_div_r_bit8 () Int)
(declare-fun fresh_pf50_div_r_bit7 () Int)
(declare-fun fresh_pf49_div_r_bit6 () Int)
(declare-fun fresh_pf48_div_r_bit5 () Int)
(declare-fun fresh_pf47_div_r_bit4 () Int)
(declare-fun fresh_pf46_div_r_bit3 () Int)
(declare-fun fresh_pf45_div_r_bit2 () Int)
(declare-fun fresh_pf44_div_r_bit1 () Int)
(declare-fun fresh_pf43_div_r_bit0 () Int)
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
(declare-fun fresh_pf19_div_r_bit8 () Int)
(declare-fun fresh_pf18_div_r_bit7 () Int)
(declare-fun fresh_pf17_div_r_bit6 () Int)
(declare-fun fresh_pf16_div_r_bit5 () Int)
(declare-fun fresh_pf15_div_r_bit4 () Int)
(declare-fun fresh_pf14_div_r_bit3 () Int)
(declare-fun fresh_pf13_div_r_bit2 () Int)
(declare-fun fresh_pf12_div_r_bit1 () Int)
(declare-fun fresh_pf11_div_r_bit0 () Int)
(define-fun let0 () Int 256)
(define-fun let1 () Int fresh_pf42_div_q_bit8)
(define-fun let2 () Int (* let1 let0))
(define-fun let3 () Int 128)
(define-fun let4 () Int fresh_pf41_div_q_bit7)
(define-fun let5 () Int (* let4 let3))
(define-fun let6 () Int 64)
(define-fun let7 () Int fresh_pf40_div_q_bit6)
(define-fun let8 () Int (* let7 let6))
(define-fun let9 () Int 32)
(define-fun let10 () Int fresh_pf39_div_q_bit5)
(define-fun let11 () Int (* let10 let9))
(define-fun let12 () Int 16)
(define-fun let13 () Int fresh_pf38_div_q_bit4)
(define-fun let14 () Int (* let13 let12))
(define-fun let15 () Int 8)
(define-fun let16 () Int fresh_pf37_div_q_bit3)
(define-fun let17 () Int (* let16 let15))
(define-fun let18 () Int 4)
(define-fun let19 () Int fresh_pf36_div_q_bit2)
(define-fun let20 () Int (* let19 let18))
(define-fun let21 () Int 2)
(define-fun let22 () Int fresh_pf35_div_q_bit1)
(define-fun let23 () Int (* let22 let21))
(define-fun let24 () Int fresh_pf34_div_q_bit0)
(define-fun let25 () Int (+ let24 let23 let20 let17 let14 let11 let8 let5 let2))
(define-fun let26 () Int fresh_pf10_div_q_bit8)
(define-fun let27 () Int (* let26 let0))
(define-fun let28 () Int fresh_pf9_div_q_bit7)
(define-fun let29 () Int (* let28 let3))
(define-fun let30 () Int fresh_pf8_div_q_bit6)
(define-fun let31 () Int (* let30 let6))
(define-fun let32 () Int fresh_pf7_div_q_bit5)
(define-fun let33 () Int (* let32 let9))
(define-fun let34 () Int fresh_pf6_div_q_bit4)
(define-fun let35 () Int (* let34 let12))
(define-fun let36 () Int fresh_pf5_div_q_bit3)
(define-fun let37 () Int (* let36 let15))
(define-fun let38 () Int fresh_pf4_div_q_bit2)
(define-fun let39 () Int (* let38 let18))
(define-fun let40 () Int fresh_pf3_div_q_bit1)
(define-fun let41 () Int (* let40 let21))
(define-fun let42 () Int fresh_pf2_div_q_bit0)
(define-fun let43 () Int (+ let42 let41 let39 let37 let35 let33 let31 let29 let27))
(define-fun let44 () Bool (= (mod (- let43 let25) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let45 () Int b_def_2_uint)
(define-fun let46 () Int b_def_1_uint)
(define-fun let47 () Bool (= (mod (- let46 let45) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let48 () Int a_def_2_uint)
(define-fun let49 () Int a_def_1_uint)
(define-fun let50 () Bool (= (mod (- let49 let48) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let51 () Bool (and let50 let47))
(define-fun let52 () Int 0)
(define-fun let53 () Int fresh_pf63_cmp_bit9)
(define-fun let54 () Int 1)
(define-fun let55 () Int fresh_pf53_is_zero)
(define-fun let56 () Int (- let55))
(define-fun let57 () Int (+ let56 let54))
(define-fun let58 () Int (* let57 let53))
(define-fun let59 () Bool (= (mod (- let58 let52) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let60 () Int 512)
(define-fun let61 () Int (- let45))
(define-fun let62 () Int fresh_pf33_div_r)
(define-fun let63 () Int (+ let62 let61 let60))
(define-fun let64 () Int (* let53 let60))
(define-fun let65 () Int fresh_pf62_cmp_bit8)
(define-fun let66 () Int (* let65 let0))
(define-fun let67 () Int fresh_pf61_cmp_bit7)
(define-fun let68 () Int (* let67 let3))
(define-fun let69 () Int fresh_pf60_cmp_bit6)
(define-fun let70 () Int (* let69 let6))
(define-fun let71 () Int fresh_pf59_cmp_bit5)
(define-fun let72 () Int (* let71 let9))
(define-fun let73 () Int fresh_pf58_cmp_bit4)
(define-fun let74 () Int (* let73 let12))
(define-fun let75 () Int fresh_pf57_cmp_bit3)
(define-fun let76 () Int (* let75 let15))
(define-fun let77 () Int fresh_pf56_cmp_bit2)
(define-fun let78 () Int (* let77 let18))
(define-fun let79 () Int fresh_pf55_cmp_bit1)
(define-fun let80 () Int (* let79 let21))
(define-fun let81 () Int fresh_pf54_cmp_bit0)
(define-fun let82 () Int (+ let81 let80 let78 let76 let74 let72 let70 let68 let66 let64))
(define-fun let83 () Bool (= (mod (- let82 let63) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let84 () Int (* let53 let53))
(define-fun let85 () Bool (= (mod (- let84 let53) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let86 () Int (* let65 let65))
(define-fun let87 () Bool (= (mod (- let86 let65) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let88 () Int (* let67 let67))
(define-fun let89 () Bool (= (mod (- let88 let67) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let90 () Int (* let69 let69))
(define-fun let91 () Bool (= (mod (- let90 let69) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let92 () Int (* let71 let71))
(define-fun let93 () Bool (= (mod (- let92 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let94 () Int (* let73 let73))
(define-fun let95 () Bool (= (mod (- let94 let73) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let96 () Int (* let75 let75))
(define-fun let97 () Bool (= (mod (- let96 let75) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let98 () Int (* let77 let77))
(define-fun let99 () Bool (= (mod (- let98 let77) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let100 () Int (* let79 let79))
(define-fun let101 () Bool (= (mod (- let100 let79) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let102 () Int (* let81 let81))
(define-fun let103 () Bool (= (mod (- let102 let81) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let104 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184002)
(define-fun let105 () Int fresh_pf32_div_q)
(define-fun let106 () Int (+ let105 let104))
(define-fun let107 () Int (* let55 let106))
(define-fun let108 () Bool (= (mod (- let107 let52) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let109 () Int fresh_pf52_is_zero_inv)
(define-fun let110 () Int (* let109 let106))
(define-fun let111 () Bool (= (mod (- let110 let57) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let112 () Int (- let62))
(define-fun let113 () Int (+ let48 let112))
(define-fun let114 () Int (* let105 let45))
(define-fun let115 () Bool (= (mod (- let114 let113) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let116 () Int fresh_pf51_div_r_bit8)
(define-fun let117 () Int (* let116 let0))
(define-fun let118 () Int fresh_pf50_div_r_bit7)
(define-fun let119 () Int (* let118 let3))
(define-fun let120 () Int fresh_pf49_div_r_bit6)
(define-fun let121 () Int (* let120 let6))
(define-fun let122 () Int fresh_pf48_div_r_bit5)
(define-fun let123 () Int (* let122 let9))
(define-fun let124 () Int fresh_pf47_div_r_bit4)
(define-fun let125 () Int (* let124 let12))
(define-fun let126 () Int fresh_pf46_div_r_bit3)
(define-fun let127 () Int (* let126 let15))
(define-fun let128 () Int fresh_pf45_div_r_bit2)
(define-fun let129 () Int (* let128 let18))
(define-fun let130 () Int fresh_pf44_div_r_bit1)
(define-fun let131 () Int (* let130 let21))
(define-fun let132 () Int fresh_pf43_div_r_bit0)
(define-fun let133 () Int (+ let132 let131 let129 let127 let125 let123 let121 let119 let117))
(define-fun let134 () Bool (= (mod (- let133 let62) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let135 () Int (* let116 let116))
(define-fun let136 () Bool (= (mod (- let135 let116) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let137 () Int (* let118 let118))
(define-fun let138 () Bool (= (mod (- let137 let118) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let139 () Int (* let120 let120))
(define-fun let140 () Bool (= (mod (- let139 let120) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let141 () Int (* let122 let122))
(define-fun let142 () Bool (= (mod (- let141 let122) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let143 () Int (* let124 let124))
(define-fun let144 () Bool (= (mod (- let143 let124) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let145 () Int (* let126 let126))
(define-fun let146 () Bool (= (mod (- let145 let126) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let147 () Int (* let128 let128))
(define-fun let148 () Bool (= (mod (- let147 let128) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let149 () Int (* let130 let130))
(define-fun let150 () Bool (= (mod (- let149 let130) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let151 () Int (* let132 let132))
(define-fun let152 () Bool (= (mod (- let151 let132) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let153 () Bool (= (mod (- let25 let105) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let154 () Int (* let1 let1))
(define-fun let155 () Bool (= (mod (- let154 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let156 () Int (* let4 let4))
(define-fun let157 () Bool (= (mod (- let156 let4) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let158 () Int (* let7 let7))
(define-fun let159 () Bool (= (mod (- let158 let7) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let160 () Int (* let10 let10))
(define-fun let161 () Bool (= (mod (- let160 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let162 () Int (* let13 let13))
(define-fun let163 () Bool (= (mod (- let162 let13) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let164 () Int (* let16 let16))
(define-fun let165 () Bool (= (mod (- let164 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let166 () Int (* let19 let19))
(define-fun let167 () Bool (= (mod (- let166 let19) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let168 () Int (* let22 let22))
(define-fun let169 () Bool (= (mod (- let168 let22) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let170 () Int (* let24 let24))
(define-fun let171 () Bool (= (mod (- let170 let24) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let172 () Bool (and let171 let169 let167 let165 let163 let161 let159 let157 let155 let153 let152 let150 let148 let146 let144 let142 let140 let138 let136 let134 let115 let111 let108 let103 let101 let99 let97 let95 let93 let91 let89 let87 let85 let83 let59))
(define-fun let173 () Int fresh_pf31_cmp_bit9)
(define-fun let174 () Int fresh_pf21_is_zero)
(define-fun let175 () Int (- let174))
(define-fun let176 () Int (+ let175 let54))
(define-fun let177 () Int (* let176 let173))
(define-fun let178 () Bool (= (mod (- let177 let52) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let179 () Int (- let46))
(define-fun let180 () Int fresh_pf1_div_r)
(define-fun let181 () Int (+ let180 let179 let60))
(define-fun let182 () Int (* let173 let60))
(define-fun let183 () Int fresh_pf30_cmp_bit8)
(define-fun let184 () Int (* let183 let0))
(define-fun let185 () Int fresh_pf29_cmp_bit7)
(define-fun let186 () Int (* let185 let3))
(define-fun let187 () Int fresh_pf28_cmp_bit6)
(define-fun let188 () Int (* let187 let6))
(define-fun let189 () Int fresh_pf27_cmp_bit5)
(define-fun let190 () Int (* let189 let9))
(define-fun let191 () Int fresh_pf26_cmp_bit4)
(define-fun let192 () Int (* let191 let12))
(define-fun let193 () Int fresh_pf25_cmp_bit3)
(define-fun let194 () Int (* let193 let15))
(define-fun let195 () Int fresh_pf24_cmp_bit2)
(define-fun let196 () Int (* let195 let18))
(define-fun let197 () Int fresh_pf23_cmp_bit1)
(define-fun let198 () Int (* let197 let21))
(define-fun let199 () Int fresh_pf22_cmp_bit0)
(define-fun let200 () Int (+ let199 let198 let196 let194 let192 let190 let188 let186 let184 let182))
(define-fun let201 () Bool (= (mod (- let200 let181) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let202 () Int (* let173 let173))
(define-fun let203 () Bool (= (mod (- let202 let173) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let204 () Int (* let183 let183))
(define-fun let205 () Bool (= (mod (- let204 let183) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let206 () Int (* let185 let185))
(define-fun let207 () Bool (= (mod (- let206 let185) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let208 () Int (* let187 let187))
(define-fun let209 () Bool (= (mod (- let208 let187) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let210 () Int (* let189 let189))
(define-fun let211 () Bool (= (mod (- let210 let189) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let212 () Int (* let191 let191))
(define-fun let213 () Bool (= (mod (- let212 let191) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let214 () Int (* let193 let193))
(define-fun let215 () Bool (= (mod (- let214 let193) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let216 () Int (* let195 let195))
(define-fun let217 () Bool (= (mod (- let216 let195) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let218 () Int (* let197 let197))
(define-fun let219 () Bool (= (mod (- let218 let197) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let220 () Int (* let199 let199))
(define-fun let221 () Bool (= (mod (- let220 let199) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let222 () Int fresh_pf0_div_q)
(define-fun let223 () Int (+ let222 let104))
(define-fun let224 () Int (* let174 let223))
(define-fun let225 () Bool (= (mod (- let224 let52) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let226 () Int fresh_pf20_is_zero_inv)
(define-fun let227 () Int (* let226 let223))
(define-fun let228 () Bool (= (mod (- let227 let176) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let229 () Int (- let180))
(define-fun let230 () Int (+ let49 let229))
(define-fun let231 () Int (* let222 let46))
(define-fun let232 () Bool (= (mod (- let231 let230) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let233 () Int fresh_pf19_div_r_bit8)
(define-fun let234 () Int (* let233 let0))
(define-fun let235 () Int fresh_pf18_div_r_bit7)
(define-fun let236 () Int (* let235 let3))
(define-fun let237 () Int fresh_pf17_div_r_bit6)
(define-fun let238 () Int (* let237 let6))
(define-fun let239 () Int fresh_pf16_div_r_bit5)
(define-fun let240 () Int (* let239 let9))
(define-fun let241 () Int fresh_pf15_div_r_bit4)
(define-fun let242 () Int (* let241 let12))
(define-fun let243 () Int fresh_pf14_div_r_bit3)
(define-fun let244 () Int (* let243 let15))
(define-fun let245 () Int fresh_pf13_div_r_bit2)
(define-fun let246 () Int (* let245 let18))
(define-fun let247 () Int fresh_pf12_div_r_bit1)
(define-fun let248 () Int (* let247 let21))
(define-fun let249 () Int fresh_pf11_div_r_bit0)
(define-fun let250 () Int (+ let249 let248 let246 let244 let242 let240 let238 let236 let234))
(define-fun let251 () Bool (= (mod (- let250 let180) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let252 () Int (* let233 let233))
(define-fun let253 () Bool (= (mod (- let252 let233) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let254 () Int (* let235 let235))
(define-fun let255 () Bool (= (mod (- let254 let235) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let256 () Int (* let237 let237))
(define-fun let257 () Bool (= (mod (- let256 let237) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let258 () Int (* let239 let239))
(define-fun let259 () Bool (= (mod (- let258 let239) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let260 () Int (* let241 let241))
(define-fun let261 () Bool (= (mod (- let260 let241) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let262 () Int (* let243 let243))
(define-fun let263 () Bool (= (mod (- let262 let243) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let264 () Int (* let245 let245))
(define-fun let265 () Bool (= (mod (- let264 let245) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let266 () Int (* let247 let247))
(define-fun let267 () Bool (= (mod (- let266 let247) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let268 () Int (* let249 let249))
(define-fun let269 () Bool (= (mod (- let268 let249) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let270 () Bool (= (mod (- let43 let222) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let271 () Int (* let26 let26))
(define-fun let272 () Bool (= (mod (- let271 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let273 () Int (* let28 let28))
(define-fun let274 () Bool (= (mod (- let273 let28) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let275 () Int (* let30 let30))
(define-fun let276 () Bool (= (mod (- let275 let30) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let277 () Int (* let32 let32))
(define-fun let278 () Bool (= (mod (- let277 let32) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let279 () Int (* let34 let34))
(define-fun let280 () Bool (= (mod (- let279 let34) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let281 () Int (* let36 let36))
(define-fun let282 () Bool (= (mod (- let281 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let283 () Int (* let38 let38))
(define-fun let284 () Bool (= (mod (- let283 let38) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let285 () Int (* let40 let40))
(define-fun let286 () Bool (= (mod (- let285 let40) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let287 () Int (* let42 let42))
(define-fun let288 () Bool (= (mod (- let287 let42) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let289 () Bool (and let288 let286 let284 let282 let280 let278 let276 let274 let272 let270 let269 let267 let265 let263 let261 let259 let257 let255 let253 let251 let232 let228 let225 let221 let219 let217 let215 let213 let211 let209 let207 let205 let203 let201 let178))
(define-fun let290 () Bool (and let289 let172 let51))
(define-fun let291 () Bool (=> let290 let44))
(define-fun let292 () Bool (not let291))
(define-fun let42!p () (Poly Int) (PConst fresh_pf2_div_q_bit0))
(define-fun let287!p () (Poly Int) (PMul let42!p let42!p))
(define-fun let40!p () (Poly Int) (PConst fresh_pf3_div_q_bit1))
(define-fun let285!p () (Poly Int) (PMul let40!p let40!p))
(define-fun let38!p () (Poly Int) (PConst fresh_pf4_div_q_bit2))
(define-fun let283!p () (Poly Int) (PMul let38!p let38!p))
(define-fun let36!p () (Poly Int) (PConst fresh_pf5_div_q_bit3))
(define-fun let281!p () (Poly Int) (PMul let36!p let36!p))
(define-fun let34!p () (Poly Int) (PConst fresh_pf6_div_q_bit4))
(define-fun let279!p () (Poly Int) (PMul let34!p let34!p))
(define-fun let32!p () (Poly Int) (PConst fresh_pf7_div_q_bit5))
(define-fun let277!p () (Poly Int) (PMul let32!p let32!p))
(define-fun let30!p () (Poly Int) (PConst fresh_pf8_div_q_bit6))
(define-fun let275!p () (Poly Int) (PMul let30!p let30!p))
(define-fun let28!p () (Poly Int) (PConst fresh_pf9_div_q_bit7))
(define-fun let273!p () (Poly Int) (PMul let28!p let28!p))
(define-fun let26!p () (Poly Int) (PConst fresh_pf10_div_q_bit8))
(define-fun let271!p () (Poly Int) (PMul let26!p let26!p))
(define-fun let21!p () (Poly Int) (PConst 2))
(define-fun let41!p () (Poly Int) (PMul let40!p let21!p))
(define-fun let18!p () (Poly Int) (PConst 4))
(define-fun let39!p () (Poly Int) (PMul let38!p let18!p))
(define-fun let15!p () (Poly Int) (PConst 8))
(define-fun let37!p () (Poly Int) (PMul let36!p let15!p))
(define-fun let12!p () (Poly Int) (PConst 16))
(define-fun let35!p () (Poly Int) (PMul let34!p let12!p))
(define-fun let9!p () (Poly Int) (PConst 32))
(define-fun let33!p () (Poly Int) (PMul let32!p let9!p))
(define-fun let6!p () (Poly Int) (PConst 64))
(define-fun let31!p () (Poly Int) (PMul let30!p let6!p))
(define-fun let3!p () (Poly Int) (PConst 128))
(define-fun let29!p () (Poly Int) (PMul let28!p let3!p))
(define-fun let0!p () (Poly Int) (PConst 256))
(define-fun let27!p () (Poly Int) (PMul let26!p let0!p))
(define-fun let43!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let42!p let41!p) let39!p) let37!p) let35!p) let33!p) let31!p) let29!p) let27!p))
(define-fun let222!p () (Poly Int) (PConst fresh_pf0_div_q))
(define-fun let249!p () (Poly Int) (PConst fresh_pf11_div_r_bit0))
(define-fun let268!p () (Poly Int) (PMul let249!p let249!p))
(define-fun let247!p () (Poly Int) (PConst fresh_pf12_div_r_bit1))
(define-fun let266!p () (Poly Int) (PMul let247!p let247!p))
(define-fun let245!p () (Poly Int) (PConst fresh_pf13_div_r_bit2))
(define-fun let264!p () (Poly Int) (PMul let245!p let245!p))
(define-fun let243!p () (Poly Int) (PConst fresh_pf14_div_r_bit3))
(define-fun let262!p () (Poly Int) (PMul let243!p let243!p))
(define-fun let241!p () (Poly Int) (PConst fresh_pf15_div_r_bit4))
(define-fun let260!p () (Poly Int) (PMul let241!p let241!p))
(define-fun let239!p () (Poly Int) (PConst fresh_pf16_div_r_bit5))
(define-fun let258!p () (Poly Int) (PMul let239!p let239!p))
(define-fun let237!p () (Poly Int) (PConst fresh_pf17_div_r_bit6))
(define-fun let256!p () (Poly Int) (PMul let237!p let237!p))
(define-fun let235!p () (Poly Int) (PConst fresh_pf18_div_r_bit7))
(define-fun let254!p () (Poly Int) (PMul let235!p let235!p))
(define-fun let233!p () (Poly Int) (PConst fresh_pf19_div_r_bit8))
(define-fun let252!p () (Poly Int) (PMul let233!p let233!p))
(define-fun let248!p () (Poly Int) (PMul let247!p let21!p))
(define-fun let246!p () (Poly Int) (PMul let245!p let18!p))
(define-fun let244!p () (Poly Int) (PMul let243!p let15!p))
(define-fun let242!p () (Poly Int) (PMul let241!p let12!p))
(define-fun let240!p () (Poly Int) (PMul let239!p let9!p))
(define-fun let238!p () (Poly Int) (PMul let237!p let6!p))
(define-fun let236!p () (Poly Int) (PMul let235!p let3!p))
(define-fun let234!p () (Poly Int) (PMul let233!p let0!p))
(define-fun let250!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let249!p let248!p) let246!p) let244!p) let242!p) let240!p) let238!p) let236!p) let234!p))
(define-fun let180!p () (Poly Int) (PConst fresh_pf1_div_r))
(define-fun let46!p () (Poly Int) (PConst b_def_1_uint))
(define-fun let231!p () (Poly Int) (PMul let222!p let46!p))
(define-fun let49!p () (Poly Int) (PConst a_def_1_uint))
(define-fun let229!p () (Poly Int) (PNeg let180!p))
(define-fun let230!p () (Poly Int) (PAdd let49!p let229!p))
(define-fun let226!p () (Poly Int) (PConst fresh_pf20_is_zero_inv))
(define-fun let104!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184002))
(define-fun let223!p () (Poly Int) (PAdd let222!p let104!p))
(define-fun let227!p () (Poly Int) (PMul let226!p let223!p))
(define-fun let174!p () (Poly Int) (PConst fresh_pf21_is_zero))
(define-fun let175!p () (Poly Int) (PNeg let174!p))
(define-fun let54!p () (Poly Int) (PConst 1))
(define-fun let176!p () (Poly Int) (PAdd let175!p let54!p))
(define-fun let224!p () (Poly Int) (PMul let174!p let223!p))
(define-fun let52!p () (Poly Int) (PConst 0))
(define-fun let199!p () (Poly Int) (PConst fresh_pf22_cmp_bit0))
(define-fun let220!p () (Poly Int) (PMul let199!p let199!p))
(define-fun let197!p () (Poly Int) (PConst fresh_pf23_cmp_bit1))
(define-fun let218!p () (Poly Int) (PMul let197!p let197!p))
(define-fun let195!p () (Poly Int) (PConst fresh_pf24_cmp_bit2))
(define-fun let216!p () (Poly Int) (PMul let195!p let195!p))
(define-fun let193!p () (Poly Int) (PConst fresh_pf25_cmp_bit3))
(define-fun let214!p () (Poly Int) (PMul let193!p let193!p))
(define-fun let191!p () (Poly Int) (PConst fresh_pf26_cmp_bit4))
(define-fun let212!p () (Poly Int) (PMul let191!p let191!p))
(define-fun let189!p () (Poly Int) (PConst fresh_pf27_cmp_bit5))
(define-fun let210!p () (Poly Int) (PMul let189!p let189!p))
(define-fun let187!p () (Poly Int) (PConst fresh_pf28_cmp_bit6))
(define-fun let208!p () (Poly Int) (PMul let187!p let187!p))
(define-fun let185!p () (Poly Int) (PConst fresh_pf29_cmp_bit7))
(define-fun let206!p () (Poly Int) (PMul let185!p let185!p))
(define-fun let183!p () (Poly Int) (PConst fresh_pf30_cmp_bit8))
(define-fun let204!p () (Poly Int) (PMul let183!p let183!p))
(define-fun let173!p () (Poly Int) (PConst fresh_pf31_cmp_bit9))
(define-fun let202!p () (Poly Int) (PMul let173!p let173!p))
(define-fun let198!p () (Poly Int) (PMul let197!p let21!p))
(define-fun let196!p () (Poly Int) (PMul let195!p let18!p))
(define-fun let194!p () (Poly Int) (PMul let193!p let15!p))
(define-fun let192!p () (Poly Int) (PMul let191!p let12!p))
(define-fun let190!p () (Poly Int) (PMul let189!p let9!p))
(define-fun let188!p () (Poly Int) (PMul let187!p let6!p))
(define-fun let186!p () (Poly Int) (PMul let185!p let3!p))
(define-fun let184!p () (Poly Int) (PMul let183!p let0!p))
(define-fun let60!p () (Poly Int) (PConst 512))
(define-fun let182!p () (Poly Int) (PMul let173!p let60!p))
(define-fun let200!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let199!p let198!p) let196!p) let194!p) let192!p) let190!p) let188!p) let186!p) let184!p) let182!p))
(define-fun let179!p () (Poly Int) (PNeg let46!p))
(define-fun let181!p () (Poly Int) (PAdd (PAdd let180!p let179!p) let60!p))
(define-fun let177!p () (Poly Int) (PMul let176!p let173!p))
(define-fun let24!p () (Poly Int) (PConst fresh_pf34_div_q_bit0))
(define-fun let170!p () (Poly Int) (PMul let24!p let24!p))
(define-fun let22!p () (Poly Int) (PConst fresh_pf35_div_q_bit1))
(define-fun let168!p () (Poly Int) (PMul let22!p let22!p))
(define-fun let19!p () (Poly Int) (PConst fresh_pf36_div_q_bit2))
(define-fun let166!p () (Poly Int) (PMul let19!p let19!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf37_div_q_bit3))
(define-fun let164!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let13!p () (Poly Int) (PConst fresh_pf38_div_q_bit4))
(define-fun let162!p () (Poly Int) (PMul let13!p let13!p))
(define-fun let10!p () (Poly Int) (PConst fresh_pf39_div_q_bit5))
(define-fun let160!p () (Poly Int) (PMul let10!p let10!p))
(define-fun let7!p () (Poly Int) (PConst fresh_pf40_div_q_bit6))
(define-fun let158!p () (Poly Int) (PMul let7!p let7!p))
(define-fun let4!p () (Poly Int) (PConst fresh_pf41_div_q_bit7))
(define-fun let156!p () (Poly Int) (PMul let4!p let4!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf42_div_q_bit8))
(define-fun let154!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let23!p () (Poly Int) (PMul let22!p let21!p))
(define-fun let20!p () (Poly Int) (PMul let19!p let18!p))
(define-fun let17!p () (Poly Int) (PMul let16!p let15!p))
(define-fun let14!p () (Poly Int) (PMul let13!p let12!p))
(define-fun let11!p () (Poly Int) (PMul let10!p let9!p))
(define-fun let8!p () (Poly Int) (PMul let7!p let6!p))
(define-fun let5!p () (Poly Int) (PMul let4!p let3!p))
(define-fun let2!p () (Poly Int) (PMul let1!p let0!p))
(define-fun let25!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let24!p let23!p) let20!p) let17!p) let14!p) let11!p) let8!p) let5!p) let2!p))
(define-fun let105!p () (Poly Int) (PConst fresh_pf32_div_q))
(define-fun let132!p () (Poly Int) (PConst fresh_pf43_div_r_bit0))
(define-fun let151!p () (Poly Int) (PMul let132!p let132!p))
(define-fun let130!p () (Poly Int) (PConst fresh_pf44_div_r_bit1))
(define-fun let149!p () (Poly Int) (PMul let130!p let130!p))
(define-fun let128!p () (Poly Int) (PConst fresh_pf45_div_r_bit2))
(define-fun let147!p () (Poly Int) (PMul let128!p let128!p))
(define-fun let126!p () (Poly Int) (PConst fresh_pf46_div_r_bit3))
(define-fun let145!p () (Poly Int) (PMul let126!p let126!p))
(define-fun let124!p () (Poly Int) (PConst fresh_pf47_div_r_bit4))
(define-fun let143!p () (Poly Int) (PMul let124!p let124!p))
(define-fun let122!p () (Poly Int) (PConst fresh_pf48_div_r_bit5))
(define-fun let141!p () (Poly Int) (PMul let122!p let122!p))
(define-fun let120!p () (Poly Int) (PConst fresh_pf49_div_r_bit6))
(define-fun let139!p () (Poly Int) (PMul let120!p let120!p))
(define-fun let118!p () (Poly Int) (PConst fresh_pf50_div_r_bit7))
(define-fun let137!p () (Poly Int) (PMul let118!p let118!p))
(define-fun let116!p () (Poly Int) (PConst fresh_pf51_div_r_bit8))
(define-fun let135!p () (Poly Int) (PMul let116!p let116!p))
(define-fun let131!p () (Poly Int) (PMul let130!p let21!p))
(define-fun let129!p () (Poly Int) (PMul let128!p let18!p))
(define-fun let127!p () (Poly Int) (PMul let126!p let15!p))
(define-fun let125!p () (Poly Int) (PMul let124!p let12!p))
(define-fun let123!p () (Poly Int) (PMul let122!p let9!p))
(define-fun let121!p () (Poly Int) (PMul let120!p let6!p))
(define-fun let119!p () (Poly Int) (PMul let118!p let3!p))
(define-fun let117!p () (Poly Int) (PMul let116!p let0!p))
(define-fun let133!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let132!p let131!p) let129!p) let127!p) let125!p) let123!p) let121!p) let119!p) let117!p))
(define-fun let62!p () (Poly Int) (PConst fresh_pf33_div_r))
(define-fun let45!p () (Poly Int) (PConst b_def_2_uint))
(define-fun let114!p () (Poly Int) (PMul let105!p let45!p))
(define-fun let48!p () (Poly Int) (PConst a_def_2_uint))
(define-fun let112!p () (Poly Int) (PNeg let62!p))
(define-fun let113!p () (Poly Int) (PAdd let48!p let112!p))
(define-fun let109!p () (Poly Int) (PConst fresh_pf52_is_zero_inv))
(define-fun let106!p () (Poly Int) (PAdd let105!p let104!p))
(define-fun let110!p () (Poly Int) (PMul let109!p let106!p))
(define-fun let55!p () (Poly Int) (PConst fresh_pf53_is_zero))
(define-fun let56!p () (Poly Int) (PNeg let55!p))
(define-fun let57!p () (Poly Int) (PAdd let56!p let54!p))
(define-fun let107!p () (Poly Int) (PMul let55!p let106!p))
(define-fun let81!p () (Poly Int) (PConst fresh_pf54_cmp_bit0))
(define-fun let102!p () (Poly Int) (PMul let81!p let81!p))
(define-fun let79!p () (Poly Int) (PConst fresh_pf55_cmp_bit1))
(define-fun let100!p () (Poly Int) (PMul let79!p let79!p))
(define-fun let77!p () (Poly Int) (PConst fresh_pf56_cmp_bit2))
(define-fun let98!p () (Poly Int) (PMul let77!p let77!p))
(define-fun let75!p () (Poly Int) (PConst fresh_pf57_cmp_bit3))
(define-fun let96!p () (Poly Int) (PMul let75!p let75!p))
(define-fun let73!p () (Poly Int) (PConst fresh_pf58_cmp_bit4))
(define-fun let94!p () (Poly Int) (PMul let73!p let73!p))
(define-fun let71!p () (Poly Int) (PConst fresh_pf59_cmp_bit5))
(define-fun let92!p () (Poly Int) (PMul let71!p let71!p))
(define-fun let69!p () (Poly Int) (PConst fresh_pf60_cmp_bit6))
(define-fun let90!p () (Poly Int) (PMul let69!p let69!p))
(define-fun let67!p () (Poly Int) (PConst fresh_pf61_cmp_bit7))
(define-fun let88!p () (Poly Int) (PMul let67!p let67!p))
(define-fun let65!p () (Poly Int) (PConst fresh_pf62_cmp_bit8))
(define-fun let86!p () (Poly Int) (PMul let65!p let65!p))
(define-fun let53!p () (Poly Int) (PConst fresh_pf63_cmp_bit9))
(define-fun let84!p () (Poly Int) (PMul let53!p let53!p))
(define-fun let80!p () (Poly Int) (PMul let79!p let21!p))
(define-fun let78!p () (Poly Int) (PMul let77!p let18!p))
(define-fun let76!p () (Poly Int) (PMul let75!p let15!p))
(define-fun let74!p () (Poly Int) (PMul let73!p let12!p))
(define-fun let72!p () (Poly Int) (PMul let71!p let9!p))
(define-fun let70!p () (Poly Int) (PMul let69!p let6!p))
(define-fun let68!p () (Poly Int) (PMul let67!p let3!p))
(define-fun let66!p () (Poly Int) (PMul let65!p let0!p))
(define-fun let64!p () (Poly Int) (PMul let53!p let60!p))
(define-fun let82!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let81!p let80!p) let78!p) let76!p) let74!p) let72!p) let70!p) let68!p) let66!p) let64!p))
(define-fun let61!p () (Poly Int) (PNeg let45!p))
(define-fun let63!p () (Poly Int) (PAdd (PAdd let62!p let61!p) let60!p))
(define-fun let58!p () (Poly Int) (PMul let57!p let53!p))
; native part
(assert (>= fresh_pf42_div_q_bit8 0)) ; native 0
(assert (< fresh_pf42_div_q_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf41_div_q_bit7 0)) ; native 2
(assert (< fresh_pf41_div_q_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf40_div_q_bit6 0)) ; native 4
(assert (< fresh_pf40_div_q_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf39_div_q_bit5 0)) ; native 6
(assert (< fresh_pf39_div_q_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf38_div_q_bit4 0)) ; native 8
(assert (< fresh_pf38_div_q_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf37_div_q_bit3 0)) ; native 10
(assert (< fresh_pf37_div_q_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf36_div_q_bit2 0)) ; native 12
(assert (< fresh_pf36_div_q_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf35_div_q_bit1 0)) ; native 14
(assert (< fresh_pf35_div_q_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf34_div_q_bit0 0)) ; native 16
(assert (< fresh_pf34_div_q_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf10_div_q_bit8 0)) ; native 18
(assert (< fresh_pf10_div_q_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf9_div_q_bit7 0)) ; native 20
(assert (< fresh_pf9_div_q_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf8_div_q_bit6 0)) ; native 22
(assert (< fresh_pf8_div_q_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf7_div_q_bit5 0)) ; native 24
(assert (< fresh_pf7_div_q_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf6_div_q_bit4 0)) ; native 26
(assert (< fresh_pf6_div_q_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf5_div_q_bit3 0)) ; native 28
(assert (< fresh_pf5_div_q_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf4_div_q_bit2 0)) ; native 30
(assert (< fresh_pf4_div_q_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf3_div_q_bit1 0)) ; native 32
(assert (< fresh_pf3_div_q_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf2_div_q_bit0 0)) ; native 34
(assert (< fresh_pf2_div_q_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= b_def_2_uint 0)) ; native 36
(assert (< b_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= b_def_1_uint 0)) ; native 38
(assert (< b_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= a_def_2_uint 0)) ; native 40
(assert (< a_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= a_def_1_uint 0)) ; native 42
(assert (< a_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= fresh_pf63_cmp_bit9 0)) ; native 44
(assert (< fresh_pf63_cmp_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= fresh_pf53_is_zero 0)) ; native 46
(assert (< fresh_pf53_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= fresh_pf33_div_r 0)) ; native 48
(assert (< fresh_pf33_div_r 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= fresh_pf62_cmp_bit8 0)) ; native 50
(assert (< fresh_pf62_cmp_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= fresh_pf61_cmp_bit7 0)) ; native 52
(assert (< fresh_pf61_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= fresh_pf60_cmp_bit6 0)) ; native 54
(assert (< fresh_pf60_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= fresh_pf59_cmp_bit5 0)) ; native 56
(assert (< fresh_pf59_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= fresh_pf58_cmp_bit4 0)) ; native 58
(assert (< fresh_pf58_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= fresh_pf57_cmp_bit3 0)) ; native 60
(assert (< fresh_pf57_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= fresh_pf56_cmp_bit2 0)) ; native 62
(assert (< fresh_pf56_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= fresh_pf55_cmp_bit1 0)) ; native 64
(assert (< fresh_pf55_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= fresh_pf54_cmp_bit0 0)) ; native 66
(assert (< fresh_pf54_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= fresh_pf32_div_q 0)) ; native 68
(assert (< fresh_pf32_div_q 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= fresh_pf52_is_zero_inv 0)) ; native 70
(assert (< fresh_pf52_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= fresh_pf51_div_r_bit8 0)) ; native 72
(assert (< fresh_pf51_div_r_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= fresh_pf50_div_r_bit7 0)) ; native 74
(assert (< fresh_pf50_div_r_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert (>= fresh_pf49_div_r_bit6 0)) ; native 76
(assert (< fresh_pf49_div_r_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 77
(assert (>= fresh_pf48_div_r_bit5 0)) ; native 78
(assert (< fresh_pf48_div_r_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 79
(assert (>= fresh_pf47_div_r_bit4 0)) ; native 80
(assert (< fresh_pf47_div_r_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 81
(assert (>= fresh_pf46_div_r_bit3 0)) ; native 82
(assert (< fresh_pf46_div_r_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 83
(assert (>= fresh_pf45_div_r_bit2 0)) ; native 84
(assert (< fresh_pf45_div_r_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 85
(assert (>= fresh_pf44_div_r_bit1 0)) ; native 86
(assert (< fresh_pf44_div_r_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 87
(assert (>= fresh_pf43_div_r_bit0 0)) ; native 88
(assert (< fresh_pf43_div_r_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 89
(assert (>= fresh_pf31_cmp_bit9 0)) ; native 90
(assert (< fresh_pf31_cmp_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 91
(assert (>= fresh_pf21_is_zero 0)) ; native 92
(assert (< fresh_pf21_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 93
(assert (>= fresh_pf1_div_r 0)) ; native 94
(assert (< fresh_pf1_div_r 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 95
(assert (>= fresh_pf30_cmp_bit8 0)) ; native 96
(assert (< fresh_pf30_cmp_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 97
(assert (>= fresh_pf29_cmp_bit7 0)) ; native 98
(assert (< fresh_pf29_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 99
(assert (>= fresh_pf28_cmp_bit6 0)) ; native 100
(assert (< fresh_pf28_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 101
(assert (>= fresh_pf27_cmp_bit5 0)) ; native 102
(assert (< fresh_pf27_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 103
(assert (>= fresh_pf26_cmp_bit4 0)) ; native 104
(assert (< fresh_pf26_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 105
(assert (>= fresh_pf25_cmp_bit3 0)) ; native 106
(assert (< fresh_pf25_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 107
(assert (>= fresh_pf24_cmp_bit2 0)) ; native 108
(assert (< fresh_pf24_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 109
(assert (>= fresh_pf23_cmp_bit1 0)) ; native 110
(assert (< fresh_pf23_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 111
(assert (>= fresh_pf22_cmp_bit0 0)) ; native 112
(assert (< fresh_pf22_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 113
(assert (>= fresh_pf0_div_q 0)) ; native 114
(assert (< fresh_pf0_div_q 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 115
(assert (>= fresh_pf20_is_zero_inv 0)) ; native 116
(assert (< fresh_pf20_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 117
(assert (>= fresh_pf19_div_r_bit8 0)) ; native 118
(assert (< fresh_pf19_div_r_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 119
(assert (>= fresh_pf18_div_r_bit7 0)) ; native 120
(assert (< fresh_pf18_div_r_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 121
(assert (>= fresh_pf17_div_r_bit6 0)) ; native 122
(assert (< fresh_pf17_div_r_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 123
(assert (>= fresh_pf16_div_r_bit5 0)) ; native 124
(assert (< fresh_pf16_div_r_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 125
(assert (>= fresh_pf15_div_r_bit4 0)) ; native 126
(assert (< fresh_pf15_div_r_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 127
(assert (>= fresh_pf14_div_r_bit3 0)) ; native 128
(assert (< fresh_pf14_div_r_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 129
(assert (>= fresh_pf13_div_r_bit2 0)) ; native 130
(assert (< fresh_pf13_div_r_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 131
(assert (>= fresh_pf12_div_r_bit1 0)) ; native 132
(assert (< fresh_pf12_div_r_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 133
(assert (>= fresh_pf11_div_r_bit0 0)) ; native 134
(assert (< fresh_pf11_div_r_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 135
(assert let288) ; native 136
(assert let286) ; native 137
(assert let284) ; native 138
(assert let282) ; native 139
(assert let280) ; native 140
(assert let278) ; native 141
(assert let276) ; native 142
(assert let274) ; native 143
(assert let272) ; native 144
(assert let270) ; native 145
(assert let269) ; native 146
(assert let267) ; native 147
(assert let265) ; native 148
(assert let263) ; native 149
(assert let261) ; native 150
(assert let259) ; native 151
(assert let257) ; native 152
(assert let255) ; native 153
(assert let253) ; native 154
(assert let251) ; native 155
(assert let232) ; native 156
(assert let228) ; native 157
(assert let225) ; native 158
(assert let221) ; native 159
(assert let219) ; native 160
(assert let217) ; native 161
(assert let215) ; native 162
(assert let213) ; native 163
(assert let211) ; native 164
(assert let209) ; native 165
(assert let207) ; native 166
(assert let205) ; native 167
(assert let203) ; native 168
(assert let201) ; native 169
(assert let178) ; native 170
(assert let171) ; native 171
(assert let169) ; native 172
(assert let167) ; native 173
(assert let165) ; native 174
(assert let163) ; native 175
(assert let161) ; native 176
(assert let159) ; native 177
(assert let157) ; native 178
(assert let155) ; native 179
(assert let153) ; native 180
(assert let152) ; native 181
(assert let150) ; native 182
(assert let148) ; native 183
(assert let146) ; native 184
(assert let144) ; native 185
(assert let142) ; native 186
(assert let140) ; native 187
(assert let138) ; native 188
(assert let136) ; native 189
(assert let134) ; native 190
(assert let115) ; native 191
(assert let111) ; native 192
(assert let108) ; native 193
(assert let103) ; native 194
(assert let101) ; native 195
(assert let99) ; native 196
(assert let97) ; native 197
(assert let95) ; native 198
(assert let93) ; native 199
(assert let91) ; native 200
(assert let89) ; native 201
(assert let87) ; native 202
(assert let85) ; native 203
(assert let83) ; native 204
(assert let59) ; native 205
(assert let50) ; native 206
(assert let47) ; native 207
(assert (not let44)) ; native 208
; algebraic part
(assert (eqmodP1 let287!p let42!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 136
(assert (eqmodP1 let285!p let40!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 137
(assert (eqmodP1 let283!p let38!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 138
(assert (eqmodP1 let281!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 139
(assert (eqmodP1 let279!p let34!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 140
(assert (eqmodP1 let277!p let32!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 141
(assert (eqmodP1 let275!p let30!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 142
(assert (eqmodP1 let273!p let28!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 143
(assert (eqmodP1 let271!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 144
(assert (eqmodP1 let43!p let222!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 145
(assert (eqmodP1 let268!p let249!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 146
(assert (eqmodP1 let266!p let247!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 147
(assert (eqmodP1 let264!p let245!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 148
(assert (eqmodP1 let262!p let243!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 149
(assert (eqmodP1 let260!p let241!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 150
(assert (eqmodP1 let258!p let239!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 151
(assert (eqmodP1 let256!p let237!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 152
(assert (eqmodP1 let254!p let235!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 153
(assert (eqmodP1 let252!p let233!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 154
(assert (eqmodP1 let250!p let180!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 155
(assert (eqmodP1 let231!p let230!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 156
(assert (eqmodP1 let227!p let176!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 157
(assert (eqmodP1 let224!p let52!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 158
(assert (eqmodP1 let220!p let199!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 159
(assert (eqmodP1 let218!p let197!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 160
(assert (eqmodP1 let216!p let195!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 161
(assert (eqmodP1 let214!p let193!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 162
(assert (eqmodP1 let212!p let191!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 163
(assert (eqmodP1 let210!p let189!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 164
(assert (eqmodP1 let208!p let187!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 165
(assert (eqmodP1 let206!p let185!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 166
(assert (eqmodP1 let204!p let183!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 167
(assert (eqmodP1 let202!p let173!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 168
(assert (eqmodP1 let200!p let181!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 169
(assert (eqmodP1 let177!p let52!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 170
(assert (eqmodP1 let170!p let24!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 171
(assert (eqmodP1 let168!p let22!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 172
(assert (eqmodP1 let166!p let19!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 173
(assert (eqmodP1 let164!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 174
(assert (eqmodP1 let162!p let13!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 175
(assert (eqmodP1 let160!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 176
(assert (eqmodP1 let158!p let7!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 177
(assert (eqmodP1 let156!p let4!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 178
(assert (eqmodP1 let154!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 179
(assert (eqmodP1 let25!p let105!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 180
(assert (eqmodP1 let151!p let132!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 181
(assert (eqmodP1 let149!p let130!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 182
(assert (eqmodP1 let147!p let128!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 183
(assert (eqmodP1 let145!p let126!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 184
(assert (eqmodP1 let143!p let124!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 185
(assert (eqmodP1 let141!p let122!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 186
(assert (eqmodP1 let139!p let120!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 187
(assert (eqmodP1 let137!p let118!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 188
(assert (eqmodP1 let135!p let116!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 189
(assert (eqmodP1 let133!p let62!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 190
(assert (eqmodP1 let114!p let113!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 191
(assert (eqmodP1 let110!p let57!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 192
(assert (eqmodP1 let107!p let52!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 193
(assert (eqmodP1 let102!p let81!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 194
(assert (eqmodP1 let100!p let79!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 195
(assert (eqmodP1 let98!p let77!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 196
(assert (eqmodP1 let96!p let75!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 197
(assert (eqmodP1 let94!p let73!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 198
(assert (eqmodP1 let92!p let71!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 199
(assert (eqmodP1 let90!p let69!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 200
(assert (eqmodP1 let88!p let67!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 201
(assert (eqmodP1 let86!p let65!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 202
(assert (eqmodP1 let84!p let53!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 203
(assert (eqmodP1 let82!p let63!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 204
(assert (eqmodP1 let58!p let52!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 205
(assert (eqmodP1 let49!p let48!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 206
(assert (eqmodP1 let46!p let45!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 207
(assert (not (eqmodP1 let43!p let25!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 208
(check-sat)
(exit)
