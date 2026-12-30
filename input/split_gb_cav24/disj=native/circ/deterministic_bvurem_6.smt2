; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvurem_6.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 54/54/54/54 disj 0/0/0/0 neg 1/1/1/1 other 100/0/100/0; selectors 0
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
(declare-fun fresh_pf36_div_r_bit5 () Int)
(declare-fun fresh_pf35_div_r_bit4 () Int)
(declare-fun fresh_pf34_div_r_bit3 () Int)
(declare-fun fresh_pf33_div_r_bit2 () Int)
(declare-fun fresh_pf32_div_r_bit1 () Int)
(declare-fun fresh_pf31_div_r_bit0 () Int)
(declare-fun fresh_pf13_div_r_bit5 () Int)
(declare-fun fresh_pf12_div_r_bit4 () Int)
(declare-fun fresh_pf11_div_r_bit3 () Int)
(declare-fun fresh_pf10_div_r_bit2 () Int)
(declare-fun fresh_pf9_div_r_bit1 () Int)
(declare-fun fresh_pf8_div_r_bit0 () Int)
(declare-fun b_def_2_uint () Int)
(declare-fun b_def_1_uint () Int)
(declare-fun a_def_2_uint () Int)
(declare-fun a_def_1_uint () Int)
(declare-fun fresh_pf45_cmp_bit6 () Int)
(declare-fun fresh_pf38_is_zero () Int)
(declare-fun fresh_pf24_div_r () Int)
(declare-fun fresh_pf44_cmp_bit5 () Int)
(declare-fun fresh_pf43_cmp_bit4 () Int)
(declare-fun fresh_pf42_cmp_bit3 () Int)
(declare-fun fresh_pf41_cmp_bit2 () Int)
(declare-fun fresh_pf40_cmp_bit1 () Int)
(declare-fun fresh_pf39_cmp_bit0 () Int)
(declare-fun fresh_pf23_div_q () Int)
(declare-fun fresh_pf37_is_zero_inv () Int)
(declare-fun fresh_pf30_div_q_bit5 () Int)
(declare-fun fresh_pf29_div_q_bit4 () Int)
(declare-fun fresh_pf28_div_q_bit3 () Int)
(declare-fun fresh_pf27_div_q_bit2 () Int)
(declare-fun fresh_pf26_div_q_bit1 () Int)
(declare-fun fresh_pf25_div_q_bit0 () Int)
(declare-fun fresh_pf22_cmp_bit6 () Int)
(declare-fun fresh_pf15_is_zero () Int)
(declare-fun fresh_pf1_div_r () Int)
(declare-fun fresh_pf21_cmp_bit5 () Int)
(declare-fun fresh_pf20_cmp_bit4 () Int)
(declare-fun fresh_pf19_cmp_bit3 () Int)
(declare-fun fresh_pf18_cmp_bit2 () Int)
(declare-fun fresh_pf17_cmp_bit1 () Int)
(declare-fun fresh_pf16_cmp_bit0 () Int)
(declare-fun fresh_pf0_div_q () Int)
(declare-fun fresh_pf14_is_zero_inv () Int)
(declare-fun fresh_pf7_div_q_bit5 () Int)
(declare-fun fresh_pf6_div_q_bit4 () Int)
(declare-fun fresh_pf5_div_q_bit3 () Int)
(declare-fun fresh_pf4_div_q_bit2 () Int)
(declare-fun fresh_pf3_div_q_bit1 () Int)
(declare-fun fresh_pf2_div_q_bit0 () Int)
(define-fun let0 () Int 32)
(define-fun let1 () Int fresh_pf36_div_r_bit5)
(define-fun let2 () Int (* let1 let0))
(define-fun let3 () Int 16)
(define-fun let4 () Int fresh_pf35_div_r_bit4)
(define-fun let5 () Int (* let4 let3))
(define-fun let6 () Int 8)
(define-fun let7 () Int fresh_pf34_div_r_bit3)
(define-fun let8 () Int (* let7 let6))
(define-fun let9 () Int 4)
(define-fun let10 () Int fresh_pf33_div_r_bit2)
(define-fun let11 () Int (* let10 let9))
(define-fun let12 () Int 2)
(define-fun let13 () Int fresh_pf32_div_r_bit1)
(define-fun let14 () Int (* let13 let12))
(define-fun let15 () Int fresh_pf31_div_r_bit0)
(define-fun let16 () Int (+ let15 let14 let11 let8 let5 let2))
(define-fun let17 () Int fresh_pf13_div_r_bit5)
(define-fun let18 () Int (* let17 let0))
(define-fun let19 () Int fresh_pf12_div_r_bit4)
(define-fun let20 () Int (* let19 let3))
(define-fun let21 () Int fresh_pf11_div_r_bit3)
(define-fun let22 () Int (* let21 let6))
(define-fun let23 () Int fresh_pf10_div_r_bit2)
(define-fun let24 () Int (* let23 let9))
(define-fun let25 () Int fresh_pf9_div_r_bit1)
(define-fun let26 () Int (* let25 let12))
(define-fun let27 () Int fresh_pf8_div_r_bit0)
(define-fun let28 () Int (+ let27 let26 let24 let22 let20 let18))
(define-fun let29 () Bool (= (mod (- let28 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let30 () Int b_def_2_uint)
(define-fun let31 () Int b_def_1_uint)
(define-fun let32 () Bool (= (mod (- let31 let30) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let33 () Int a_def_2_uint)
(define-fun let34 () Int a_def_1_uint)
(define-fun let35 () Bool (= (mod (- let34 let33) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let36 () Bool (and let35 let32))
(define-fun let37 () Int 0)
(define-fun let38 () Int fresh_pf45_cmp_bit6)
(define-fun let39 () Int 1)
(define-fun let40 () Int fresh_pf38_is_zero)
(define-fun let41 () Int (- let40))
(define-fun let42 () Int (+ let41 let39))
(define-fun let43 () Int (* let42 let38))
(define-fun let44 () Bool (= (mod (- let43 let37) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let45 () Int 64)
(define-fun let46 () Int (- let30))
(define-fun let47 () Int fresh_pf24_div_r)
(define-fun let48 () Int (+ let47 let46 let45))
(define-fun let49 () Int (* let38 let45))
(define-fun let50 () Int fresh_pf44_cmp_bit5)
(define-fun let51 () Int (* let50 let0))
(define-fun let52 () Int fresh_pf43_cmp_bit4)
(define-fun let53 () Int (* let52 let3))
(define-fun let54 () Int fresh_pf42_cmp_bit3)
(define-fun let55 () Int (* let54 let6))
(define-fun let56 () Int fresh_pf41_cmp_bit2)
(define-fun let57 () Int (* let56 let9))
(define-fun let58 () Int fresh_pf40_cmp_bit1)
(define-fun let59 () Int (* let58 let12))
(define-fun let60 () Int fresh_pf39_cmp_bit0)
(define-fun let61 () Int (+ let60 let59 let57 let55 let53 let51 let49))
(define-fun let62 () Bool (= (mod (- let61 let48) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let63 () Int (* let38 let38))
(define-fun let64 () Bool (= (mod (- let63 let38) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let65 () Int (* let50 let50))
(define-fun let66 () Bool (= (mod (- let65 let50) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let67 () Int (* let52 let52))
(define-fun let68 () Bool (= (mod (- let67 let52) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let69 () Int (* let54 let54))
(define-fun let70 () Bool (= (mod (- let69 let54) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let71 () Int (* let56 let56))
(define-fun let72 () Bool (= (mod (- let71 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let73 () Int (* let58 let58))
(define-fun let74 () Bool (= (mod (- let73 let58) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let75 () Int (* let60 let60))
(define-fun let76 () Bool (= (mod (- let75 let60) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let77 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184450)
(define-fun let78 () Int fresh_pf23_div_q)
(define-fun let79 () Int (+ let78 let77))
(define-fun let80 () Int (* let40 let79))
(define-fun let81 () Bool (= (mod (- let80 let37) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let82 () Int fresh_pf37_is_zero_inv)
(define-fun let83 () Int (* let82 let79))
(define-fun let84 () Bool (= (mod (- let83 let42) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let85 () Int (- let47))
(define-fun let86 () Int (+ let33 let85))
(define-fun let87 () Int (* let78 let30))
(define-fun let88 () Bool (= (mod (- let87 let86) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let89 () Bool (= (mod (- let16 let47) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let90 () Int (* let1 let1))
(define-fun let91 () Bool (= (mod (- let90 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let92 () Int (* let4 let4))
(define-fun let93 () Bool (= (mod (- let92 let4) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let94 () Int (* let7 let7))
(define-fun let95 () Bool (= (mod (- let94 let7) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let96 () Int (* let10 let10))
(define-fun let97 () Bool (= (mod (- let96 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let98 () Int (* let13 let13))
(define-fun let99 () Bool (= (mod (- let98 let13) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let100 () Int (* let15 let15))
(define-fun let101 () Bool (= (mod (- let100 let15) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let102 () Int fresh_pf30_div_q_bit5)
(define-fun let103 () Int (* let102 let0))
(define-fun let104 () Int fresh_pf29_div_q_bit4)
(define-fun let105 () Int (* let104 let3))
(define-fun let106 () Int fresh_pf28_div_q_bit3)
(define-fun let107 () Int (* let106 let6))
(define-fun let108 () Int fresh_pf27_div_q_bit2)
(define-fun let109 () Int (* let108 let9))
(define-fun let110 () Int fresh_pf26_div_q_bit1)
(define-fun let111 () Int (* let110 let12))
(define-fun let112 () Int fresh_pf25_div_q_bit0)
(define-fun let113 () Int (+ let112 let111 let109 let107 let105 let103))
(define-fun let114 () Bool (= (mod (- let113 let78) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let115 () Int (* let102 let102))
(define-fun let116 () Bool (= (mod (- let115 let102) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let117 () Int (* let104 let104))
(define-fun let118 () Bool (= (mod (- let117 let104) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let119 () Int (* let106 let106))
(define-fun let120 () Bool (= (mod (- let119 let106) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let121 () Int (* let108 let108))
(define-fun let122 () Bool (= (mod (- let121 let108) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let123 () Int (* let110 let110))
(define-fun let124 () Bool (= (mod (- let123 let110) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let125 () Int (* let112 let112))
(define-fun let126 () Bool (= (mod (- let125 let112) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let127 () Bool (and let126 let124 let122 let120 let118 let116 let114 let101 let99 let97 let95 let93 let91 let89 let88 let84 let81 let76 let74 let72 let70 let68 let66 let64 let62 let44))
(define-fun let128 () Int fresh_pf22_cmp_bit6)
(define-fun let129 () Int fresh_pf15_is_zero)
(define-fun let130 () Int (- let129))
(define-fun let131 () Int (+ let130 let39))
(define-fun let132 () Int (* let131 let128))
(define-fun let133 () Bool (= (mod (- let132 let37) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let134 () Int (- let31))
(define-fun let135 () Int fresh_pf1_div_r)
(define-fun let136 () Int (+ let135 let134 let45))
(define-fun let137 () Int (* let128 let45))
(define-fun let138 () Int fresh_pf21_cmp_bit5)
(define-fun let139 () Int (* let138 let0))
(define-fun let140 () Int fresh_pf20_cmp_bit4)
(define-fun let141 () Int (* let140 let3))
(define-fun let142 () Int fresh_pf19_cmp_bit3)
(define-fun let143 () Int (* let142 let6))
(define-fun let144 () Int fresh_pf18_cmp_bit2)
(define-fun let145 () Int (* let144 let9))
(define-fun let146 () Int fresh_pf17_cmp_bit1)
(define-fun let147 () Int (* let146 let12))
(define-fun let148 () Int fresh_pf16_cmp_bit0)
(define-fun let149 () Int (+ let148 let147 let145 let143 let141 let139 let137))
(define-fun let150 () Bool (= (mod (- let149 let136) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let151 () Int (* let128 let128))
(define-fun let152 () Bool (= (mod (- let151 let128) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let153 () Int (* let138 let138))
(define-fun let154 () Bool (= (mod (- let153 let138) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let155 () Int (* let140 let140))
(define-fun let156 () Bool (= (mod (- let155 let140) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let157 () Int (* let142 let142))
(define-fun let158 () Bool (= (mod (- let157 let142) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let159 () Int (* let144 let144))
(define-fun let160 () Bool (= (mod (- let159 let144) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let161 () Int (* let146 let146))
(define-fun let162 () Bool (= (mod (- let161 let146) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let163 () Int (* let148 let148))
(define-fun let164 () Bool (= (mod (- let163 let148) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let165 () Int fresh_pf0_div_q)
(define-fun let166 () Int (+ let165 let77))
(define-fun let167 () Int (* let129 let166))
(define-fun let168 () Bool (= (mod (- let167 let37) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let169 () Int fresh_pf14_is_zero_inv)
(define-fun let170 () Int (* let169 let166))
(define-fun let171 () Bool (= (mod (- let170 let131) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let172 () Int (- let135))
(define-fun let173 () Int (+ let34 let172))
(define-fun let174 () Int (* let165 let31))
(define-fun let175 () Bool (= (mod (- let174 let173) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let176 () Bool (= (mod (- let28 let135) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let177 () Int (* let17 let17))
(define-fun let178 () Bool (= (mod (- let177 let17) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let179 () Int (* let19 let19))
(define-fun let180 () Bool (= (mod (- let179 let19) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let181 () Int (* let21 let21))
(define-fun let182 () Bool (= (mod (- let181 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let183 () Int (* let23 let23))
(define-fun let184 () Bool (= (mod (- let183 let23) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let185 () Int (* let25 let25))
(define-fun let186 () Bool (= (mod (- let185 let25) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let187 () Int (* let27 let27))
(define-fun let188 () Bool (= (mod (- let187 let27) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let189 () Int fresh_pf7_div_q_bit5)
(define-fun let190 () Int (* let189 let0))
(define-fun let191 () Int fresh_pf6_div_q_bit4)
(define-fun let192 () Int (* let191 let3))
(define-fun let193 () Int fresh_pf5_div_q_bit3)
(define-fun let194 () Int (* let193 let6))
(define-fun let195 () Int fresh_pf4_div_q_bit2)
(define-fun let196 () Int (* let195 let9))
(define-fun let197 () Int fresh_pf3_div_q_bit1)
(define-fun let198 () Int (* let197 let12))
(define-fun let199 () Int fresh_pf2_div_q_bit0)
(define-fun let200 () Int (+ let199 let198 let196 let194 let192 let190))
(define-fun let201 () Bool (= (mod (- let200 let165) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let202 () Int (* let189 let189))
(define-fun let203 () Bool (= (mod (- let202 let189) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let204 () Int (* let191 let191))
(define-fun let205 () Bool (= (mod (- let204 let191) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let206 () Int (* let193 let193))
(define-fun let207 () Bool (= (mod (- let206 let193) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let208 () Int (* let195 let195))
(define-fun let209 () Bool (= (mod (- let208 let195) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let210 () Int (* let197 let197))
(define-fun let211 () Bool (= (mod (- let210 let197) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let212 () Int (* let199 let199))
(define-fun let213 () Bool (= (mod (- let212 let199) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let214 () Bool (and let213 let211 let209 let207 let205 let203 let201 let188 let186 let184 let182 let180 let178 let176 let175 let171 let168 let164 let162 let160 let158 let156 let154 let152 let150 let133))
(define-fun let215 () Bool (and let214 let127 let36))
(define-fun let216 () Bool (=> let215 let29))
(define-fun let217 () Bool (not let216))
(define-fun let199!p () (Poly Int) (PConst fresh_pf2_div_q_bit0))
(define-fun let212!p () (Poly Int) (PMul let199!p let199!p))
(define-fun let197!p () (Poly Int) (PConst fresh_pf3_div_q_bit1))
(define-fun let210!p () (Poly Int) (PMul let197!p let197!p))
(define-fun let195!p () (Poly Int) (PConst fresh_pf4_div_q_bit2))
(define-fun let208!p () (Poly Int) (PMul let195!p let195!p))
(define-fun let193!p () (Poly Int) (PConst fresh_pf5_div_q_bit3))
(define-fun let206!p () (Poly Int) (PMul let193!p let193!p))
(define-fun let191!p () (Poly Int) (PConst fresh_pf6_div_q_bit4))
(define-fun let204!p () (Poly Int) (PMul let191!p let191!p))
(define-fun let189!p () (Poly Int) (PConst fresh_pf7_div_q_bit5))
(define-fun let202!p () (Poly Int) (PMul let189!p let189!p))
(define-fun let12!p () (Poly Int) (PConst 2))
(define-fun let198!p () (Poly Int) (PMul let197!p let12!p))
(define-fun let9!p () (Poly Int) (PConst 4))
(define-fun let196!p () (Poly Int) (PMul let195!p let9!p))
(define-fun let6!p () (Poly Int) (PConst 8))
(define-fun let194!p () (Poly Int) (PMul let193!p let6!p))
(define-fun let3!p () (Poly Int) (PConst 16))
(define-fun let192!p () (Poly Int) (PMul let191!p let3!p))
(define-fun let0!p () (Poly Int) (PConst 32))
(define-fun let190!p () (Poly Int) (PMul let189!p let0!p))
(define-fun let200!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let199!p let198!p) let196!p) let194!p) let192!p) let190!p))
(define-fun let165!p () (Poly Int) (PConst fresh_pf0_div_q))
(define-fun let27!p () (Poly Int) (PConst fresh_pf8_div_r_bit0))
(define-fun let187!p () (Poly Int) (PMul let27!p let27!p))
(define-fun let25!p () (Poly Int) (PConst fresh_pf9_div_r_bit1))
(define-fun let185!p () (Poly Int) (PMul let25!p let25!p))
(define-fun let23!p () (Poly Int) (PConst fresh_pf10_div_r_bit2))
(define-fun let183!p () (Poly Int) (PMul let23!p let23!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf11_div_r_bit3))
(define-fun let181!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let19!p () (Poly Int) (PConst fresh_pf12_div_r_bit4))
(define-fun let179!p () (Poly Int) (PMul let19!p let19!p))
(define-fun let17!p () (Poly Int) (PConst fresh_pf13_div_r_bit5))
(define-fun let177!p () (Poly Int) (PMul let17!p let17!p))
(define-fun let26!p () (Poly Int) (PMul let25!p let12!p))
(define-fun let24!p () (Poly Int) (PMul let23!p let9!p))
(define-fun let22!p () (Poly Int) (PMul let21!p let6!p))
(define-fun let20!p () (Poly Int) (PMul let19!p let3!p))
(define-fun let18!p () (Poly Int) (PMul let17!p let0!p))
(define-fun let28!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let27!p let26!p) let24!p) let22!p) let20!p) let18!p))
(define-fun let135!p () (Poly Int) (PConst fresh_pf1_div_r))
(define-fun let31!p () (Poly Int) (PConst b_def_1_uint))
(define-fun let174!p () (Poly Int) (PMul let165!p let31!p))
(define-fun let34!p () (Poly Int) (PConst a_def_1_uint))
(define-fun let172!p () (Poly Int) (PNeg let135!p))
(define-fun let173!p () (Poly Int) (PAdd let34!p let172!p))
(define-fun let169!p () (Poly Int) (PConst fresh_pf14_is_zero_inv))
(define-fun let77!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184450))
(define-fun let166!p () (Poly Int) (PAdd let165!p let77!p))
(define-fun let170!p () (Poly Int) (PMul let169!p let166!p))
(define-fun let129!p () (Poly Int) (PConst fresh_pf15_is_zero))
(define-fun let130!p () (Poly Int) (PNeg let129!p))
(define-fun let39!p () (Poly Int) (PConst 1))
(define-fun let131!p () (Poly Int) (PAdd let130!p let39!p))
(define-fun let167!p () (Poly Int) (PMul let129!p let166!p))
(define-fun let37!p () (Poly Int) (PConst 0))
(define-fun let148!p () (Poly Int) (PConst fresh_pf16_cmp_bit0))
(define-fun let163!p () (Poly Int) (PMul let148!p let148!p))
(define-fun let146!p () (Poly Int) (PConst fresh_pf17_cmp_bit1))
(define-fun let161!p () (Poly Int) (PMul let146!p let146!p))
(define-fun let144!p () (Poly Int) (PConst fresh_pf18_cmp_bit2))
(define-fun let159!p () (Poly Int) (PMul let144!p let144!p))
(define-fun let142!p () (Poly Int) (PConst fresh_pf19_cmp_bit3))
(define-fun let157!p () (Poly Int) (PMul let142!p let142!p))
(define-fun let140!p () (Poly Int) (PConst fresh_pf20_cmp_bit4))
(define-fun let155!p () (Poly Int) (PMul let140!p let140!p))
(define-fun let138!p () (Poly Int) (PConst fresh_pf21_cmp_bit5))
(define-fun let153!p () (Poly Int) (PMul let138!p let138!p))
(define-fun let128!p () (Poly Int) (PConst fresh_pf22_cmp_bit6))
(define-fun let151!p () (Poly Int) (PMul let128!p let128!p))
(define-fun let147!p () (Poly Int) (PMul let146!p let12!p))
(define-fun let145!p () (Poly Int) (PMul let144!p let9!p))
(define-fun let143!p () (Poly Int) (PMul let142!p let6!p))
(define-fun let141!p () (Poly Int) (PMul let140!p let3!p))
(define-fun let139!p () (Poly Int) (PMul let138!p let0!p))
(define-fun let45!p () (Poly Int) (PConst 64))
(define-fun let137!p () (Poly Int) (PMul let128!p let45!p))
(define-fun let149!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let148!p let147!p) let145!p) let143!p) let141!p) let139!p) let137!p))
(define-fun let134!p () (Poly Int) (PNeg let31!p))
(define-fun let136!p () (Poly Int) (PAdd (PAdd let135!p let134!p) let45!p))
(define-fun let132!p () (Poly Int) (PMul let131!p let128!p))
(define-fun let112!p () (Poly Int) (PConst fresh_pf25_div_q_bit0))
(define-fun let125!p () (Poly Int) (PMul let112!p let112!p))
(define-fun let110!p () (Poly Int) (PConst fresh_pf26_div_q_bit1))
(define-fun let123!p () (Poly Int) (PMul let110!p let110!p))
(define-fun let108!p () (Poly Int) (PConst fresh_pf27_div_q_bit2))
(define-fun let121!p () (Poly Int) (PMul let108!p let108!p))
(define-fun let106!p () (Poly Int) (PConst fresh_pf28_div_q_bit3))
(define-fun let119!p () (Poly Int) (PMul let106!p let106!p))
(define-fun let104!p () (Poly Int) (PConst fresh_pf29_div_q_bit4))
(define-fun let117!p () (Poly Int) (PMul let104!p let104!p))
(define-fun let102!p () (Poly Int) (PConst fresh_pf30_div_q_bit5))
(define-fun let115!p () (Poly Int) (PMul let102!p let102!p))
(define-fun let111!p () (Poly Int) (PMul let110!p let12!p))
(define-fun let109!p () (Poly Int) (PMul let108!p let9!p))
(define-fun let107!p () (Poly Int) (PMul let106!p let6!p))
(define-fun let105!p () (Poly Int) (PMul let104!p let3!p))
(define-fun let103!p () (Poly Int) (PMul let102!p let0!p))
(define-fun let113!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let112!p let111!p) let109!p) let107!p) let105!p) let103!p))
(define-fun let78!p () (Poly Int) (PConst fresh_pf23_div_q))
(define-fun let15!p () (Poly Int) (PConst fresh_pf31_div_r_bit0))
(define-fun let100!p () (Poly Int) (PMul let15!p let15!p))
(define-fun let13!p () (Poly Int) (PConst fresh_pf32_div_r_bit1))
(define-fun let98!p () (Poly Int) (PMul let13!p let13!p))
(define-fun let10!p () (Poly Int) (PConst fresh_pf33_div_r_bit2))
(define-fun let96!p () (Poly Int) (PMul let10!p let10!p))
(define-fun let7!p () (Poly Int) (PConst fresh_pf34_div_r_bit3))
(define-fun let94!p () (Poly Int) (PMul let7!p let7!p))
(define-fun let4!p () (Poly Int) (PConst fresh_pf35_div_r_bit4))
(define-fun let92!p () (Poly Int) (PMul let4!p let4!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf36_div_r_bit5))
(define-fun let90!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let14!p () (Poly Int) (PMul let13!p let12!p))
(define-fun let11!p () (Poly Int) (PMul let10!p let9!p))
(define-fun let8!p () (Poly Int) (PMul let7!p let6!p))
(define-fun let5!p () (Poly Int) (PMul let4!p let3!p))
(define-fun let2!p () (Poly Int) (PMul let1!p let0!p))
(define-fun let16!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let15!p let14!p) let11!p) let8!p) let5!p) let2!p))
(define-fun let47!p () (Poly Int) (PConst fresh_pf24_div_r))
(define-fun let30!p () (Poly Int) (PConst b_def_2_uint))
(define-fun let87!p () (Poly Int) (PMul let78!p let30!p))
(define-fun let33!p () (Poly Int) (PConst a_def_2_uint))
(define-fun let85!p () (Poly Int) (PNeg let47!p))
(define-fun let86!p () (Poly Int) (PAdd let33!p let85!p))
(define-fun let82!p () (Poly Int) (PConst fresh_pf37_is_zero_inv))
(define-fun let79!p () (Poly Int) (PAdd let78!p let77!p))
(define-fun let83!p () (Poly Int) (PMul let82!p let79!p))
(define-fun let40!p () (Poly Int) (PConst fresh_pf38_is_zero))
(define-fun let41!p () (Poly Int) (PNeg let40!p))
(define-fun let42!p () (Poly Int) (PAdd let41!p let39!p))
(define-fun let80!p () (Poly Int) (PMul let40!p let79!p))
(define-fun let60!p () (Poly Int) (PConst fresh_pf39_cmp_bit0))
(define-fun let75!p () (Poly Int) (PMul let60!p let60!p))
(define-fun let58!p () (Poly Int) (PConst fresh_pf40_cmp_bit1))
(define-fun let73!p () (Poly Int) (PMul let58!p let58!p))
(define-fun let56!p () (Poly Int) (PConst fresh_pf41_cmp_bit2))
(define-fun let71!p () (Poly Int) (PMul let56!p let56!p))
(define-fun let54!p () (Poly Int) (PConst fresh_pf42_cmp_bit3))
(define-fun let69!p () (Poly Int) (PMul let54!p let54!p))
(define-fun let52!p () (Poly Int) (PConst fresh_pf43_cmp_bit4))
(define-fun let67!p () (Poly Int) (PMul let52!p let52!p))
(define-fun let50!p () (Poly Int) (PConst fresh_pf44_cmp_bit5))
(define-fun let65!p () (Poly Int) (PMul let50!p let50!p))
(define-fun let38!p () (Poly Int) (PConst fresh_pf45_cmp_bit6))
(define-fun let63!p () (Poly Int) (PMul let38!p let38!p))
(define-fun let59!p () (Poly Int) (PMul let58!p let12!p))
(define-fun let57!p () (Poly Int) (PMul let56!p let9!p))
(define-fun let55!p () (Poly Int) (PMul let54!p let6!p))
(define-fun let53!p () (Poly Int) (PMul let52!p let3!p))
(define-fun let51!p () (Poly Int) (PMul let50!p let0!p))
(define-fun let49!p () (Poly Int) (PMul let38!p let45!p))
(define-fun let61!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let60!p let59!p) let57!p) let55!p) let53!p) let51!p) let49!p))
(define-fun let46!p () (Poly Int) (PNeg let30!p))
(define-fun let48!p () (Poly Int) (PAdd (PAdd let47!p let46!p) let45!p))
(define-fun let43!p () (Poly Int) (PMul let42!p let38!p))
; native part
(assert (>= fresh_pf36_div_r_bit5 0)) ; native 0
(assert (< fresh_pf36_div_r_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf35_div_r_bit4 0)) ; native 2
(assert (< fresh_pf35_div_r_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf34_div_r_bit3 0)) ; native 4
(assert (< fresh_pf34_div_r_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf33_div_r_bit2 0)) ; native 6
(assert (< fresh_pf33_div_r_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf32_div_r_bit1 0)) ; native 8
(assert (< fresh_pf32_div_r_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf31_div_r_bit0 0)) ; native 10
(assert (< fresh_pf31_div_r_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf13_div_r_bit5 0)) ; native 12
(assert (< fresh_pf13_div_r_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf12_div_r_bit4 0)) ; native 14
(assert (< fresh_pf12_div_r_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf11_div_r_bit3 0)) ; native 16
(assert (< fresh_pf11_div_r_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf10_div_r_bit2 0)) ; native 18
(assert (< fresh_pf10_div_r_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf9_div_r_bit1 0)) ; native 20
(assert (< fresh_pf9_div_r_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf8_div_r_bit0 0)) ; native 22
(assert (< fresh_pf8_div_r_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= b_def_2_uint 0)) ; native 24
(assert (< b_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= b_def_1_uint 0)) ; native 26
(assert (< b_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= a_def_2_uint 0)) ; native 28
(assert (< a_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= a_def_1_uint 0)) ; native 30
(assert (< a_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf45_cmp_bit6 0)) ; native 32
(assert (< fresh_pf45_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf38_is_zero 0)) ; native 34
(assert (< fresh_pf38_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf24_div_r 0)) ; native 36
(assert (< fresh_pf24_div_r 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf44_cmp_bit5 0)) ; native 38
(assert (< fresh_pf44_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= fresh_pf43_cmp_bit4 0)) ; native 40
(assert (< fresh_pf43_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= fresh_pf42_cmp_bit3 0)) ; native 42
(assert (< fresh_pf42_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= fresh_pf41_cmp_bit2 0)) ; native 44
(assert (< fresh_pf41_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= fresh_pf40_cmp_bit1 0)) ; native 46
(assert (< fresh_pf40_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= fresh_pf39_cmp_bit0 0)) ; native 48
(assert (< fresh_pf39_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= fresh_pf23_div_q 0)) ; native 50
(assert (< fresh_pf23_div_q 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= fresh_pf37_is_zero_inv 0)) ; native 52
(assert (< fresh_pf37_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= fresh_pf30_div_q_bit5 0)) ; native 54
(assert (< fresh_pf30_div_q_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= fresh_pf29_div_q_bit4 0)) ; native 56
(assert (< fresh_pf29_div_q_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= fresh_pf28_div_q_bit3 0)) ; native 58
(assert (< fresh_pf28_div_q_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= fresh_pf27_div_q_bit2 0)) ; native 60
(assert (< fresh_pf27_div_q_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= fresh_pf26_div_q_bit1 0)) ; native 62
(assert (< fresh_pf26_div_q_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= fresh_pf25_div_q_bit0 0)) ; native 64
(assert (< fresh_pf25_div_q_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= fresh_pf22_cmp_bit6 0)) ; native 66
(assert (< fresh_pf22_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= fresh_pf15_is_zero 0)) ; native 68
(assert (< fresh_pf15_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= fresh_pf1_div_r 0)) ; native 70
(assert (< fresh_pf1_div_r 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= fresh_pf21_cmp_bit5 0)) ; native 72
(assert (< fresh_pf21_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= fresh_pf20_cmp_bit4 0)) ; native 74
(assert (< fresh_pf20_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert (>= fresh_pf19_cmp_bit3 0)) ; native 76
(assert (< fresh_pf19_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 77
(assert (>= fresh_pf18_cmp_bit2 0)) ; native 78
(assert (< fresh_pf18_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 79
(assert (>= fresh_pf17_cmp_bit1 0)) ; native 80
(assert (< fresh_pf17_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 81
(assert (>= fresh_pf16_cmp_bit0 0)) ; native 82
(assert (< fresh_pf16_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 83
(assert (>= fresh_pf0_div_q 0)) ; native 84
(assert (< fresh_pf0_div_q 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 85
(assert (>= fresh_pf14_is_zero_inv 0)) ; native 86
(assert (< fresh_pf14_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 87
(assert (>= fresh_pf7_div_q_bit5 0)) ; native 88
(assert (< fresh_pf7_div_q_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 89
(assert (>= fresh_pf6_div_q_bit4 0)) ; native 90
(assert (< fresh_pf6_div_q_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 91
(assert (>= fresh_pf5_div_q_bit3 0)) ; native 92
(assert (< fresh_pf5_div_q_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 93
(assert (>= fresh_pf4_div_q_bit2 0)) ; native 94
(assert (< fresh_pf4_div_q_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 95
(assert (>= fresh_pf3_div_q_bit1 0)) ; native 96
(assert (< fresh_pf3_div_q_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 97
(assert (>= fresh_pf2_div_q_bit0 0)) ; native 98
(assert (< fresh_pf2_div_q_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 99
(assert let213) ; native 100
(assert let211) ; native 101
(assert let209) ; native 102
(assert let207) ; native 103
(assert let205) ; native 104
(assert let203) ; native 105
(assert let201) ; native 106
(assert let188) ; native 107
(assert let186) ; native 108
(assert let184) ; native 109
(assert let182) ; native 110
(assert let180) ; native 111
(assert let178) ; native 112
(assert let176) ; native 113
(assert let175) ; native 114
(assert let171) ; native 115
(assert let168) ; native 116
(assert let164) ; native 117
(assert let162) ; native 118
(assert let160) ; native 119
(assert let158) ; native 120
(assert let156) ; native 121
(assert let154) ; native 122
(assert let152) ; native 123
(assert let150) ; native 124
(assert let133) ; native 125
(assert let126) ; native 126
(assert let124) ; native 127
(assert let122) ; native 128
(assert let120) ; native 129
(assert let118) ; native 130
(assert let116) ; native 131
(assert let114) ; native 132
(assert let101) ; native 133
(assert let99) ; native 134
(assert let97) ; native 135
(assert let95) ; native 136
(assert let93) ; native 137
(assert let91) ; native 138
(assert let89) ; native 139
(assert let88) ; native 140
(assert let84) ; native 141
(assert let81) ; native 142
(assert let76) ; native 143
(assert let74) ; native 144
(assert let72) ; native 145
(assert let70) ; native 146
(assert let68) ; native 147
(assert let66) ; native 148
(assert let64) ; native 149
(assert let62) ; native 150
(assert let44) ; native 151
(assert let35) ; native 152
(assert let32) ; native 153
(assert (not let29)) ; native 154
; algebraic part
(assert (eqmodP1 let212!p let199!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 100
(assert (eqmodP1 let210!p let197!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 101
(assert (eqmodP1 let208!p let195!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 102
(assert (eqmodP1 let206!p let193!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 103
(assert (eqmodP1 let204!p let191!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 104
(assert (eqmodP1 let202!p let189!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 105
(assert (eqmodP1 let200!p let165!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 106
(assert (eqmodP1 let187!p let27!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 107
(assert (eqmodP1 let185!p let25!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 108
(assert (eqmodP1 let183!p let23!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 109
(assert (eqmodP1 let181!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 110
(assert (eqmodP1 let179!p let19!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 111
(assert (eqmodP1 let177!p let17!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 112
(assert (eqmodP1 let28!p let135!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 113
(assert (eqmodP1 let174!p let173!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 114
(assert (eqmodP1 let170!p let131!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 115
(assert (eqmodP1 let167!p let37!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 116
(assert (eqmodP1 let163!p let148!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 117
(assert (eqmodP1 let161!p let146!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 118
(assert (eqmodP1 let159!p let144!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 119
(assert (eqmodP1 let157!p let142!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 120
(assert (eqmodP1 let155!p let140!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 121
(assert (eqmodP1 let153!p let138!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 122
(assert (eqmodP1 let151!p let128!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 123
(assert (eqmodP1 let149!p let136!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 124
(assert (eqmodP1 let132!p let37!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 125
(assert (eqmodP1 let125!p let112!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 126
(assert (eqmodP1 let123!p let110!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 127
(assert (eqmodP1 let121!p let108!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 128
(assert (eqmodP1 let119!p let106!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 129
(assert (eqmodP1 let117!p let104!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 130
(assert (eqmodP1 let115!p let102!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 131
(assert (eqmodP1 let113!p let78!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 132
(assert (eqmodP1 let100!p let15!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 133
(assert (eqmodP1 let98!p let13!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 134
(assert (eqmodP1 let96!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 135
(assert (eqmodP1 let94!p let7!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 136
(assert (eqmodP1 let92!p let4!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 137
(assert (eqmodP1 let90!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 138
(assert (eqmodP1 let16!p let47!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 139
(assert (eqmodP1 let87!p let86!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 140
(assert (eqmodP1 let83!p let42!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 141
(assert (eqmodP1 let80!p let37!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 142
(assert (eqmodP1 let75!p let60!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 143
(assert (eqmodP1 let73!p let58!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 144
(assert (eqmodP1 let71!p let56!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 145
(assert (eqmodP1 let69!p let54!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 146
(assert (eqmodP1 let67!p let52!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 147
(assert (eqmodP1 let65!p let50!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 148
(assert (eqmodP1 let63!p let38!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 149
(assert (eqmodP1 let61!p let48!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 150
(assert (eqmodP1 let43!p let37!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 151
(assert (eqmodP1 let34!p let33!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 152
(assert (eqmodP1 let31!p let30!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 153
(assert (not (eqmodP1 let28!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 154
(check-sat)
(exit)
