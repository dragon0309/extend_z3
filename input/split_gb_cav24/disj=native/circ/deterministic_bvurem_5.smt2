; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvurem_5.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 48/48/48/48 disj 0/0/0/0 neg 1/1/1/1 other 88/0/88/0; selectors 0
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
(declare-fun fresh_pf31_div_r_bit4 () Int)
(declare-fun fresh_pf30_div_r_bit3 () Int)
(declare-fun fresh_pf29_div_r_bit2 () Int)
(declare-fun fresh_pf28_div_r_bit1 () Int)
(declare-fun fresh_pf27_div_r_bit0 () Int)
(declare-fun fresh_pf11_div_r_bit4 () Int)
(declare-fun fresh_pf10_div_r_bit3 () Int)
(declare-fun fresh_pf9_div_r_bit2 () Int)
(declare-fun fresh_pf8_div_r_bit1 () Int)
(declare-fun fresh_pf7_div_r_bit0 () Int)
(declare-fun b_def_2_uint () Int)
(declare-fun b_def_1_uint () Int)
(declare-fun a_def_2_uint () Int)
(declare-fun a_def_1_uint () Int)
(declare-fun fresh_pf39_cmp_bit5 () Int)
(declare-fun fresh_pf33_is_zero () Int)
(declare-fun fresh_pf21_div_r () Int)
(declare-fun fresh_pf38_cmp_bit4 () Int)
(declare-fun fresh_pf37_cmp_bit3 () Int)
(declare-fun fresh_pf36_cmp_bit2 () Int)
(declare-fun fresh_pf35_cmp_bit1 () Int)
(declare-fun fresh_pf34_cmp_bit0 () Int)
(declare-fun fresh_pf20_div_q () Int)
(declare-fun fresh_pf32_is_zero_inv () Int)
(declare-fun fresh_pf26_div_q_bit4 () Int)
(declare-fun fresh_pf25_div_q_bit3 () Int)
(declare-fun fresh_pf24_div_q_bit2 () Int)
(declare-fun fresh_pf23_div_q_bit1 () Int)
(declare-fun fresh_pf22_div_q_bit0 () Int)
(declare-fun fresh_pf19_cmp_bit5 () Int)
(declare-fun fresh_pf13_is_zero () Int)
(declare-fun fresh_pf1_div_r () Int)
(declare-fun fresh_pf18_cmp_bit4 () Int)
(declare-fun fresh_pf17_cmp_bit3 () Int)
(declare-fun fresh_pf16_cmp_bit2 () Int)
(declare-fun fresh_pf15_cmp_bit1 () Int)
(declare-fun fresh_pf14_cmp_bit0 () Int)
(declare-fun fresh_pf0_div_q () Int)
(declare-fun fresh_pf12_is_zero_inv () Int)
(declare-fun fresh_pf6_div_q_bit4 () Int)
(declare-fun fresh_pf5_div_q_bit3 () Int)
(declare-fun fresh_pf4_div_q_bit2 () Int)
(declare-fun fresh_pf3_div_q_bit1 () Int)
(declare-fun fresh_pf2_div_q_bit0 () Int)
(define-fun let0 () Int 16)
(define-fun let1 () Int fresh_pf31_div_r_bit4)
(define-fun let2 () Int (* let1 let0))
(define-fun let3 () Int 8)
(define-fun let4 () Int fresh_pf30_div_r_bit3)
(define-fun let5 () Int (* let4 let3))
(define-fun let6 () Int 4)
(define-fun let7 () Int fresh_pf29_div_r_bit2)
(define-fun let8 () Int (* let7 let6))
(define-fun let9 () Int 2)
(define-fun let10 () Int fresh_pf28_div_r_bit1)
(define-fun let11 () Int (* let10 let9))
(define-fun let12 () Int fresh_pf27_div_r_bit0)
(define-fun let13 () Int (+ let12 let11 let8 let5 let2))
(define-fun let14 () Int fresh_pf11_div_r_bit4)
(define-fun let15 () Int (* let14 let0))
(define-fun let16 () Int fresh_pf10_div_r_bit3)
(define-fun let17 () Int (* let16 let3))
(define-fun let18 () Int fresh_pf9_div_r_bit2)
(define-fun let19 () Int (* let18 let6))
(define-fun let20 () Int fresh_pf8_div_r_bit1)
(define-fun let21 () Int (* let20 let9))
(define-fun let22 () Int fresh_pf7_div_r_bit0)
(define-fun let23 () Int (+ let22 let21 let19 let17 let15))
(define-fun let24 () Bool (= (mod (- let23 let13) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let25 () Int b_def_2_uint)
(define-fun let26 () Int b_def_1_uint)
(define-fun let27 () Bool (= (mod (- let26 let25) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let28 () Int a_def_2_uint)
(define-fun let29 () Int a_def_1_uint)
(define-fun let30 () Bool (= (mod (- let29 let28) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Bool (and let30 let27))
(define-fun let32 () Int 0)
(define-fun let33 () Int fresh_pf39_cmp_bit5)
(define-fun let34 () Int 1)
(define-fun let35 () Int fresh_pf33_is_zero)
(define-fun let36 () Int (- let35))
(define-fun let37 () Int (+ let36 let34))
(define-fun let38 () Int (* let37 let33))
(define-fun let39 () Bool (= (mod (- let38 let32) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let40 () Int 32)
(define-fun let41 () Int (- let25))
(define-fun let42 () Int fresh_pf21_div_r)
(define-fun let43 () Int (+ let42 let41 let40))
(define-fun let44 () Int (* let33 let40))
(define-fun let45 () Int fresh_pf38_cmp_bit4)
(define-fun let46 () Int (* let45 let0))
(define-fun let47 () Int fresh_pf37_cmp_bit3)
(define-fun let48 () Int (* let47 let3))
(define-fun let49 () Int fresh_pf36_cmp_bit2)
(define-fun let50 () Int (* let49 let6))
(define-fun let51 () Int fresh_pf35_cmp_bit1)
(define-fun let52 () Int (* let51 let9))
(define-fun let53 () Int fresh_pf34_cmp_bit0)
(define-fun let54 () Int (+ let53 let52 let50 let48 let46 let44))
(define-fun let55 () Bool (= (mod (- let54 let43) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let56 () Int (* let33 let33))
(define-fun let57 () Bool (= (mod (- let56 let33) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let58 () Int (* let45 let45))
(define-fun let59 () Bool (= (mod (- let58 let45) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let60 () Int (* let47 let47))
(define-fun let61 () Bool (= (mod (- let60 let47) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let62 () Int (* let49 let49))
(define-fun let63 () Bool (= (mod (- let62 let49) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let64 () Int (* let51 let51))
(define-fun let65 () Bool (= (mod (- let64 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let66 () Int (* let53 let53))
(define-fun let67 () Bool (= (mod (- let66 let53) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let68 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184482)
(define-fun let69 () Int fresh_pf20_div_q)
(define-fun let70 () Int (+ let69 let68))
(define-fun let71 () Int (* let35 let70))
(define-fun let72 () Bool (= (mod (- let71 let32) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let73 () Int fresh_pf32_is_zero_inv)
(define-fun let74 () Int (* let73 let70))
(define-fun let75 () Bool (= (mod (- let74 let37) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let76 () Int (- let42))
(define-fun let77 () Int (+ let28 let76))
(define-fun let78 () Int (* let69 let25))
(define-fun let79 () Bool (= (mod (- let78 let77) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let80 () Bool (= (mod (- let13 let42) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let81 () Int (* let1 let1))
(define-fun let82 () Bool (= (mod (- let81 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let83 () Int (* let4 let4))
(define-fun let84 () Bool (= (mod (- let83 let4) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let85 () Int (* let7 let7))
(define-fun let86 () Bool (= (mod (- let85 let7) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let87 () Int (* let10 let10))
(define-fun let88 () Bool (= (mod (- let87 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let89 () Int (* let12 let12))
(define-fun let90 () Bool (= (mod (- let89 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let91 () Int fresh_pf26_div_q_bit4)
(define-fun let92 () Int (* let91 let0))
(define-fun let93 () Int fresh_pf25_div_q_bit3)
(define-fun let94 () Int (* let93 let3))
(define-fun let95 () Int fresh_pf24_div_q_bit2)
(define-fun let96 () Int (* let95 let6))
(define-fun let97 () Int fresh_pf23_div_q_bit1)
(define-fun let98 () Int (* let97 let9))
(define-fun let99 () Int fresh_pf22_div_q_bit0)
(define-fun let100 () Int (+ let99 let98 let96 let94 let92))
(define-fun let101 () Bool (= (mod (- let100 let69) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let102 () Int (* let91 let91))
(define-fun let103 () Bool (= (mod (- let102 let91) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let104 () Int (* let93 let93))
(define-fun let105 () Bool (= (mod (- let104 let93) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let106 () Int (* let95 let95))
(define-fun let107 () Bool (= (mod (- let106 let95) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let108 () Int (* let97 let97))
(define-fun let109 () Bool (= (mod (- let108 let97) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let110 () Int (* let99 let99))
(define-fun let111 () Bool (= (mod (- let110 let99) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let112 () Bool (and let111 let109 let107 let105 let103 let101 let90 let88 let86 let84 let82 let80 let79 let75 let72 let67 let65 let63 let61 let59 let57 let55 let39))
(define-fun let113 () Int fresh_pf19_cmp_bit5)
(define-fun let114 () Int fresh_pf13_is_zero)
(define-fun let115 () Int (- let114))
(define-fun let116 () Int (+ let115 let34))
(define-fun let117 () Int (* let116 let113))
(define-fun let118 () Bool (= (mod (- let117 let32) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let119 () Int (- let26))
(define-fun let120 () Int fresh_pf1_div_r)
(define-fun let121 () Int (+ let120 let119 let40))
(define-fun let122 () Int (* let113 let40))
(define-fun let123 () Int fresh_pf18_cmp_bit4)
(define-fun let124 () Int (* let123 let0))
(define-fun let125 () Int fresh_pf17_cmp_bit3)
(define-fun let126 () Int (* let125 let3))
(define-fun let127 () Int fresh_pf16_cmp_bit2)
(define-fun let128 () Int (* let127 let6))
(define-fun let129 () Int fresh_pf15_cmp_bit1)
(define-fun let130 () Int (* let129 let9))
(define-fun let131 () Int fresh_pf14_cmp_bit0)
(define-fun let132 () Int (+ let131 let130 let128 let126 let124 let122))
(define-fun let133 () Bool (= (mod (- let132 let121) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let134 () Int (* let113 let113))
(define-fun let135 () Bool (= (mod (- let134 let113) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let136 () Int (* let123 let123))
(define-fun let137 () Bool (= (mod (- let136 let123) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let138 () Int (* let125 let125))
(define-fun let139 () Bool (= (mod (- let138 let125) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let140 () Int (* let127 let127))
(define-fun let141 () Bool (= (mod (- let140 let127) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let142 () Int (* let129 let129))
(define-fun let143 () Bool (= (mod (- let142 let129) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let144 () Int (* let131 let131))
(define-fun let145 () Bool (= (mod (- let144 let131) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let146 () Int fresh_pf0_div_q)
(define-fun let147 () Int (+ let146 let68))
(define-fun let148 () Int (* let114 let147))
(define-fun let149 () Bool (= (mod (- let148 let32) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let150 () Int fresh_pf12_is_zero_inv)
(define-fun let151 () Int (* let150 let147))
(define-fun let152 () Bool (= (mod (- let151 let116) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let153 () Int (- let120))
(define-fun let154 () Int (+ let29 let153))
(define-fun let155 () Int (* let146 let26))
(define-fun let156 () Bool (= (mod (- let155 let154) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let157 () Bool (= (mod (- let23 let120) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let158 () Int (* let14 let14))
(define-fun let159 () Bool (= (mod (- let158 let14) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let160 () Int (* let16 let16))
(define-fun let161 () Bool (= (mod (- let160 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let162 () Int (* let18 let18))
(define-fun let163 () Bool (= (mod (- let162 let18) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let164 () Int (* let20 let20))
(define-fun let165 () Bool (= (mod (- let164 let20) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let166 () Int (* let22 let22))
(define-fun let167 () Bool (= (mod (- let166 let22) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let168 () Int fresh_pf6_div_q_bit4)
(define-fun let169 () Int (* let168 let0))
(define-fun let170 () Int fresh_pf5_div_q_bit3)
(define-fun let171 () Int (* let170 let3))
(define-fun let172 () Int fresh_pf4_div_q_bit2)
(define-fun let173 () Int (* let172 let6))
(define-fun let174 () Int fresh_pf3_div_q_bit1)
(define-fun let175 () Int (* let174 let9))
(define-fun let176 () Int fresh_pf2_div_q_bit0)
(define-fun let177 () Int (+ let176 let175 let173 let171 let169))
(define-fun let178 () Bool (= (mod (- let177 let146) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let179 () Int (* let168 let168))
(define-fun let180 () Bool (= (mod (- let179 let168) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let181 () Int (* let170 let170))
(define-fun let182 () Bool (= (mod (- let181 let170) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let183 () Int (* let172 let172))
(define-fun let184 () Bool (= (mod (- let183 let172) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let185 () Int (* let174 let174))
(define-fun let186 () Bool (= (mod (- let185 let174) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let187 () Int (* let176 let176))
(define-fun let188 () Bool (= (mod (- let187 let176) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let189 () Bool (and let188 let186 let184 let182 let180 let178 let167 let165 let163 let161 let159 let157 let156 let152 let149 let145 let143 let141 let139 let137 let135 let133 let118))
(define-fun let190 () Bool (and let189 let112 let31))
(define-fun let191 () Bool (=> let190 let24))
(define-fun let192 () Bool (not let191))
(define-fun let176!p () (Poly Int) (PConst fresh_pf2_div_q_bit0))
(define-fun let187!p () (Poly Int) (PMul let176!p let176!p))
(define-fun let174!p () (Poly Int) (PConst fresh_pf3_div_q_bit1))
(define-fun let185!p () (Poly Int) (PMul let174!p let174!p))
(define-fun let172!p () (Poly Int) (PConst fresh_pf4_div_q_bit2))
(define-fun let183!p () (Poly Int) (PMul let172!p let172!p))
(define-fun let170!p () (Poly Int) (PConst fresh_pf5_div_q_bit3))
(define-fun let181!p () (Poly Int) (PMul let170!p let170!p))
(define-fun let168!p () (Poly Int) (PConst fresh_pf6_div_q_bit4))
(define-fun let179!p () (Poly Int) (PMul let168!p let168!p))
(define-fun let9!p () (Poly Int) (PConst 2))
(define-fun let175!p () (Poly Int) (PMul let174!p let9!p))
(define-fun let6!p () (Poly Int) (PConst 4))
(define-fun let173!p () (Poly Int) (PMul let172!p let6!p))
(define-fun let3!p () (Poly Int) (PConst 8))
(define-fun let171!p () (Poly Int) (PMul let170!p let3!p))
(define-fun let0!p () (Poly Int) (PConst 16))
(define-fun let169!p () (Poly Int) (PMul let168!p let0!p))
(define-fun let177!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let176!p let175!p) let173!p) let171!p) let169!p))
(define-fun let146!p () (Poly Int) (PConst fresh_pf0_div_q))
(define-fun let22!p () (Poly Int) (PConst fresh_pf7_div_r_bit0))
(define-fun let166!p () (Poly Int) (PMul let22!p let22!p))
(define-fun let20!p () (Poly Int) (PConst fresh_pf8_div_r_bit1))
(define-fun let164!p () (Poly Int) (PMul let20!p let20!p))
(define-fun let18!p () (Poly Int) (PConst fresh_pf9_div_r_bit2))
(define-fun let162!p () (Poly Int) (PMul let18!p let18!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf10_div_r_bit3))
(define-fun let160!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let14!p () (Poly Int) (PConst fresh_pf11_div_r_bit4))
(define-fun let158!p () (Poly Int) (PMul let14!p let14!p))
(define-fun let21!p () (Poly Int) (PMul let20!p let9!p))
(define-fun let19!p () (Poly Int) (PMul let18!p let6!p))
(define-fun let17!p () (Poly Int) (PMul let16!p let3!p))
(define-fun let15!p () (Poly Int) (PMul let14!p let0!p))
(define-fun let23!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let22!p let21!p) let19!p) let17!p) let15!p))
(define-fun let120!p () (Poly Int) (PConst fresh_pf1_div_r))
(define-fun let26!p () (Poly Int) (PConst b_def_1_uint))
(define-fun let155!p () (Poly Int) (PMul let146!p let26!p))
(define-fun let29!p () (Poly Int) (PConst a_def_1_uint))
(define-fun let153!p () (Poly Int) (PNeg let120!p))
(define-fun let154!p () (Poly Int) (PAdd let29!p let153!p))
(define-fun let150!p () (Poly Int) (PConst fresh_pf12_is_zero_inv))
(define-fun let68!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184482))
(define-fun let147!p () (Poly Int) (PAdd let146!p let68!p))
(define-fun let151!p () (Poly Int) (PMul let150!p let147!p))
(define-fun let114!p () (Poly Int) (PConst fresh_pf13_is_zero))
(define-fun let115!p () (Poly Int) (PNeg let114!p))
(define-fun let34!p () (Poly Int) (PConst 1))
(define-fun let116!p () (Poly Int) (PAdd let115!p let34!p))
(define-fun let148!p () (Poly Int) (PMul let114!p let147!p))
(define-fun let32!p () (Poly Int) (PConst 0))
(define-fun let131!p () (Poly Int) (PConst fresh_pf14_cmp_bit0))
(define-fun let144!p () (Poly Int) (PMul let131!p let131!p))
(define-fun let129!p () (Poly Int) (PConst fresh_pf15_cmp_bit1))
(define-fun let142!p () (Poly Int) (PMul let129!p let129!p))
(define-fun let127!p () (Poly Int) (PConst fresh_pf16_cmp_bit2))
(define-fun let140!p () (Poly Int) (PMul let127!p let127!p))
(define-fun let125!p () (Poly Int) (PConst fresh_pf17_cmp_bit3))
(define-fun let138!p () (Poly Int) (PMul let125!p let125!p))
(define-fun let123!p () (Poly Int) (PConst fresh_pf18_cmp_bit4))
(define-fun let136!p () (Poly Int) (PMul let123!p let123!p))
(define-fun let113!p () (Poly Int) (PConst fresh_pf19_cmp_bit5))
(define-fun let134!p () (Poly Int) (PMul let113!p let113!p))
(define-fun let130!p () (Poly Int) (PMul let129!p let9!p))
(define-fun let128!p () (Poly Int) (PMul let127!p let6!p))
(define-fun let126!p () (Poly Int) (PMul let125!p let3!p))
(define-fun let124!p () (Poly Int) (PMul let123!p let0!p))
(define-fun let40!p () (Poly Int) (PConst 32))
(define-fun let122!p () (Poly Int) (PMul let113!p let40!p))
(define-fun let132!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let131!p let130!p) let128!p) let126!p) let124!p) let122!p))
(define-fun let119!p () (Poly Int) (PNeg let26!p))
(define-fun let121!p () (Poly Int) (PAdd (PAdd let120!p let119!p) let40!p))
(define-fun let117!p () (Poly Int) (PMul let116!p let113!p))
(define-fun let99!p () (Poly Int) (PConst fresh_pf22_div_q_bit0))
(define-fun let110!p () (Poly Int) (PMul let99!p let99!p))
(define-fun let97!p () (Poly Int) (PConst fresh_pf23_div_q_bit1))
(define-fun let108!p () (Poly Int) (PMul let97!p let97!p))
(define-fun let95!p () (Poly Int) (PConst fresh_pf24_div_q_bit2))
(define-fun let106!p () (Poly Int) (PMul let95!p let95!p))
(define-fun let93!p () (Poly Int) (PConst fresh_pf25_div_q_bit3))
(define-fun let104!p () (Poly Int) (PMul let93!p let93!p))
(define-fun let91!p () (Poly Int) (PConst fresh_pf26_div_q_bit4))
(define-fun let102!p () (Poly Int) (PMul let91!p let91!p))
(define-fun let98!p () (Poly Int) (PMul let97!p let9!p))
(define-fun let96!p () (Poly Int) (PMul let95!p let6!p))
(define-fun let94!p () (Poly Int) (PMul let93!p let3!p))
(define-fun let92!p () (Poly Int) (PMul let91!p let0!p))
(define-fun let100!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let99!p let98!p) let96!p) let94!p) let92!p))
(define-fun let69!p () (Poly Int) (PConst fresh_pf20_div_q))
(define-fun let12!p () (Poly Int) (PConst fresh_pf27_div_r_bit0))
(define-fun let89!p () (Poly Int) (PMul let12!p let12!p))
(define-fun let10!p () (Poly Int) (PConst fresh_pf28_div_r_bit1))
(define-fun let87!p () (Poly Int) (PMul let10!p let10!p))
(define-fun let7!p () (Poly Int) (PConst fresh_pf29_div_r_bit2))
(define-fun let85!p () (Poly Int) (PMul let7!p let7!p))
(define-fun let4!p () (Poly Int) (PConst fresh_pf30_div_r_bit3))
(define-fun let83!p () (Poly Int) (PMul let4!p let4!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf31_div_r_bit4))
(define-fun let81!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let11!p () (Poly Int) (PMul let10!p let9!p))
(define-fun let8!p () (Poly Int) (PMul let7!p let6!p))
(define-fun let5!p () (Poly Int) (PMul let4!p let3!p))
(define-fun let2!p () (Poly Int) (PMul let1!p let0!p))
(define-fun let13!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let12!p let11!p) let8!p) let5!p) let2!p))
(define-fun let42!p () (Poly Int) (PConst fresh_pf21_div_r))
(define-fun let25!p () (Poly Int) (PConst b_def_2_uint))
(define-fun let78!p () (Poly Int) (PMul let69!p let25!p))
(define-fun let28!p () (Poly Int) (PConst a_def_2_uint))
(define-fun let76!p () (Poly Int) (PNeg let42!p))
(define-fun let77!p () (Poly Int) (PAdd let28!p let76!p))
(define-fun let73!p () (Poly Int) (PConst fresh_pf32_is_zero_inv))
(define-fun let70!p () (Poly Int) (PAdd let69!p let68!p))
(define-fun let74!p () (Poly Int) (PMul let73!p let70!p))
(define-fun let35!p () (Poly Int) (PConst fresh_pf33_is_zero))
(define-fun let36!p () (Poly Int) (PNeg let35!p))
(define-fun let37!p () (Poly Int) (PAdd let36!p let34!p))
(define-fun let71!p () (Poly Int) (PMul let35!p let70!p))
(define-fun let53!p () (Poly Int) (PConst fresh_pf34_cmp_bit0))
(define-fun let66!p () (Poly Int) (PMul let53!p let53!p))
(define-fun let51!p () (Poly Int) (PConst fresh_pf35_cmp_bit1))
(define-fun let64!p () (Poly Int) (PMul let51!p let51!p))
(define-fun let49!p () (Poly Int) (PConst fresh_pf36_cmp_bit2))
(define-fun let62!p () (Poly Int) (PMul let49!p let49!p))
(define-fun let47!p () (Poly Int) (PConst fresh_pf37_cmp_bit3))
(define-fun let60!p () (Poly Int) (PMul let47!p let47!p))
(define-fun let45!p () (Poly Int) (PConst fresh_pf38_cmp_bit4))
(define-fun let58!p () (Poly Int) (PMul let45!p let45!p))
(define-fun let33!p () (Poly Int) (PConst fresh_pf39_cmp_bit5))
(define-fun let56!p () (Poly Int) (PMul let33!p let33!p))
(define-fun let52!p () (Poly Int) (PMul let51!p let9!p))
(define-fun let50!p () (Poly Int) (PMul let49!p let6!p))
(define-fun let48!p () (Poly Int) (PMul let47!p let3!p))
(define-fun let46!p () (Poly Int) (PMul let45!p let0!p))
(define-fun let44!p () (Poly Int) (PMul let33!p let40!p))
(define-fun let54!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let53!p let52!p) let50!p) let48!p) let46!p) let44!p))
(define-fun let41!p () (Poly Int) (PNeg let25!p))
(define-fun let43!p () (Poly Int) (PAdd (PAdd let42!p let41!p) let40!p))
(define-fun let38!p () (Poly Int) (PMul let37!p let33!p))
; native part
(assert (>= fresh_pf31_div_r_bit4 0)) ; native 0
(assert (< fresh_pf31_div_r_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf30_div_r_bit3 0)) ; native 2
(assert (< fresh_pf30_div_r_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf29_div_r_bit2 0)) ; native 4
(assert (< fresh_pf29_div_r_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf28_div_r_bit1 0)) ; native 6
(assert (< fresh_pf28_div_r_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf27_div_r_bit0 0)) ; native 8
(assert (< fresh_pf27_div_r_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf11_div_r_bit4 0)) ; native 10
(assert (< fresh_pf11_div_r_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf10_div_r_bit3 0)) ; native 12
(assert (< fresh_pf10_div_r_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf9_div_r_bit2 0)) ; native 14
(assert (< fresh_pf9_div_r_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf8_div_r_bit1 0)) ; native 16
(assert (< fresh_pf8_div_r_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf7_div_r_bit0 0)) ; native 18
(assert (< fresh_pf7_div_r_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= b_def_2_uint 0)) ; native 20
(assert (< b_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= b_def_1_uint 0)) ; native 22
(assert (< b_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= a_def_2_uint 0)) ; native 24
(assert (< a_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= a_def_1_uint 0)) ; native 26
(assert (< a_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf39_cmp_bit5 0)) ; native 28
(assert (< fresh_pf39_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf33_is_zero 0)) ; native 30
(assert (< fresh_pf33_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf21_div_r 0)) ; native 32
(assert (< fresh_pf21_div_r 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf38_cmp_bit4 0)) ; native 34
(assert (< fresh_pf38_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf37_cmp_bit3 0)) ; native 36
(assert (< fresh_pf37_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf36_cmp_bit2 0)) ; native 38
(assert (< fresh_pf36_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= fresh_pf35_cmp_bit1 0)) ; native 40
(assert (< fresh_pf35_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= fresh_pf34_cmp_bit0 0)) ; native 42
(assert (< fresh_pf34_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= fresh_pf20_div_q 0)) ; native 44
(assert (< fresh_pf20_div_q 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= fresh_pf32_is_zero_inv 0)) ; native 46
(assert (< fresh_pf32_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= fresh_pf26_div_q_bit4 0)) ; native 48
(assert (< fresh_pf26_div_q_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= fresh_pf25_div_q_bit3 0)) ; native 50
(assert (< fresh_pf25_div_q_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= fresh_pf24_div_q_bit2 0)) ; native 52
(assert (< fresh_pf24_div_q_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= fresh_pf23_div_q_bit1 0)) ; native 54
(assert (< fresh_pf23_div_q_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= fresh_pf22_div_q_bit0 0)) ; native 56
(assert (< fresh_pf22_div_q_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= fresh_pf19_cmp_bit5 0)) ; native 58
(assert (< fresh_pf19_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= fresh_pf13_is_zero 0)) ; native 60
(assert (< fresh_pf13_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= fresh_pf1_div_r 0)) ; native 62
(assert (< fresh_pf1_div_r 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= fresh_pf18_cmp_bit4 0)) ; native 64
(assert (< fresh_pf18_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= fresh_pf17_cmp_bit3 0)) ; native 66
(assert (< fresh_pf17_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= fresh_pf16_cmp_bit2 0)) ; native 68
(assert (< fresh_pf16_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= fresh_pf15_cmp_bit1 0)) ; native 70
(assert (< fresh_pf15_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= fresh_pf14_cmp_bit0 0)) ; native 72
(assert (< fresh_pf14_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= fresh_pf0_div_q 0)) ; native 74
(assert (< fresh_pf0_div_q 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert (>= fresh_pf12_is_zero_inv 0)) ; native 76
(assert (< fresh_pf12_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 77
(assert (>= fresh_pf6_div_q_bit4 0)) ; native 78
(assert (< fresh_pf6_div_q_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 79
(assert (>= fresh_pf5_div_q_bit3 0)) ; native 80
(assert (< fresh_pf5_div_q_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 81
(assert (>= fresh_pf4_div_q_bit2 0)) ; native 82
(assert (< fresh_pf4_div_q_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 83
(assert (>= fresh_pf3_div_q_bit1 0)) ; native 84
(assert (< fresh_pf3_div_q_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 85
(assert (>= fresh_pf2_div_q_bit0 0)) ; native 86
(assert (< fresh_pf2_div_q_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 87
(assert let188) ; native 88
(assert let186) ; native 89
(assert let184) ; native 90
(assert let182) ; native 91
(assert let180) ; native 92
(assert let178) ; native 93
(assert let167) ; native 94
(assert let165) ; native 95
(assert let163) ; native 96
(assert let161) ; native 97
(assert let159) ; native 98
(assert let157) ; native 99
(assert let156) ; native 100
(assert let152) ; native 101
(assert let149) ; native 102
(assert let145) ; native 103
(assert let143) ; native 104
(assert let141) ; native 105
(assert let139) ; native 106
(assert let137) ; native 107
(assert let135) ; native 108
(assert let133) ; native 109
(assert let118) ; native 110
(assert let111) ; native 111
(assert let109) ; native 112
(assert let107) ; native 113
(assert let105) ; native 114
(assert let103) ; native 115
(assert let101) ; native 116
(assert let90) ; native 117
(assert let88) ; native 118
(assert let86) ; native 119
(assert let84) ; native 120
(assert let82) ; native 121
(assert let80) ; native 122
(assert let79) ; native 123
(assert let75) ; native 124
(assert let72) ; native 125
(assert let67) ; native 126
(assert let65) ; native 127
(assert let63) ; native 128
(assert let61) ; native 129
(assert let59) ; native 130
(assert let57) ; native 131
(assert let55) ; native 132
(assert let39) ; native 133
(assert let30) ; native 134
(assert let27) ; native 135
(assert (not let24)) ; native 136
; algebraic part
(assert (eqmodP1 let187!p let176!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 88
(assert (eqmodP1 let185!p let174!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 89
(assert (eqmodP1 let183!p let172!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 90
(assert (eqmodP1 let181!p let170!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 91
(assert (eqmodP1 let179!p let168!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 92
(assert (eqmodP1 let177!p let146!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 93
(assert (eqmodP1 let166!p let22!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 94
(assert (eqmodP1 let164!p let20!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 95
(assert (eqmodP1 let162!p let18!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 96
(assert (eqmodP1 let160!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 97
(assert (eqmodP1 let158!p let14!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 98
(assert (eqmodP1 let23!p let120!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 99
(assert (eqmodP1 let155!p let154!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 100
(assert (eqmodP1 let151!p let116!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 101
(assert (eqmodP1 let148!p let32!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 102
(assert (eqmodP1 let144!p let131!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 103
(assert (eqmodP1 let142!p let129!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 104
(assert (eqmodP1 let140!p let127!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 105
(assert (eqmodP1 let138!p let125!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 106
(assert (eqmodP1 let136!p let123!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 107
(assert (eqmodP1 let134!p let113!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 108
(assert (eqmodP1 let132!p let121!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 109
(assert (eqmodP1 let117!p let32!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 110
(assert (eqmodP1 let110!p let99!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 111
(assert (eqmodP1 let108!p let97!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 112
(assert (eqmodP1 let106!p let95!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 113
(assert (eqmodP1 let104!p let93!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 114
(assert (eqmodP1 let102!p let91!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 115
(assert (eqmodP1 let100!p let69!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 116
(assert (eqmodP1 let89!p let12!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 117
(assert (eqmodP1 let87!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 118
(assert (eqmodP1 let85!p let7!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 119
(assert (eqmodP1 let83!p let4!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 120
(assert (eqmodP1 let81!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 121
(assert (eqmodP1 let13!p let42!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 122
(assert (eqmodP1 let78!p let77!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 123
(assert (eqmodP1 let74!p let37!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 124
(assert (eqmodP1 let71!p let32!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 125
(assert (eqmodP1 let66!p let53!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 126
(assert (eqmodP1 let64!p let51!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 127
(assert (eqmodP1 let62!p let49!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 128
(assert (eqmodP1 let60!p let47!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 129
(assert (eqmodP1 let58!p let45!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 130
(assert (eqmodP1 let56!p let33!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 131
(assert (eqmodP1 let54!p let43!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 132
(assert (eqmodP1 let38!p let32!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 133
(assert (eqmodP1 let29!p let28!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 134
(assert (eqmodP1 let26!p let25!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 135
(assert (not (eqmodP1 let23!p let13!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 136
(check-sat)
(exit)
