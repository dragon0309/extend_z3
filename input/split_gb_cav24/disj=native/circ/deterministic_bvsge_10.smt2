; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvsge_10.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 44/44/44/44 disj 0/0/0/0 neg 1/1/1/1 other 124/0/124/0; selectors 0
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
(declare-fun fresh_pf21_cmp_bit10 () Int)
(declare-fun fresh_pf10_cmp_bit10 () Int)
(declare-fun b_def_2_bit9 () Int)
(declare-fun b_def_1_bit9 () Int)
(declare-fun b_def_2_bit8 () Int)
(declare-fun b_def_1_bit8 () Int)
(declare-fun b_def_2_bit7 () Int)
(declare-fun b_def_1_bit7 () Int)
(declare-fun b_def_2_bit6 () Int)
(declare-fun b_def_1_bit6 () Int)
(declare-fun b_def_2_bit5 () Int)
(declare-fun b_def_1_bit5 () Int)
(declare-fun b_def_2_bit4 () Int)
(declare-fun b_def_1_bit4 () Int)
(declare-fun b_def_2_bit3 () Int)
(declare-fun b_def_1_bit3 () Int)
(declare-fun b_def_2_bit2 () Int)
(declare-fun b_def_1_bit2 () Int)
(declare-fun b_def_2_bit1 () Int)
(declare-fun b_def_1_bit1 () Int)
(declare-fun b_def_2_bit0 () Int)
(declare-fun b_def_1_bit0 () Int)
(declare-fun a_def_2_bit9 () Int)
(declare-fun a_def_1_bit9 () Int)
(declare-fun a_def_2_bit8 () Int)
(declare-fun a_def_1_bit8 () Int)
(declare-fun a_def_2_bit7 () Int)
(declare-fun a_def_1_bit7 () Int)
(declare-fun a_def_2_bit6 () Int)
(declare-fun a_def_1_bit6 () Int)
(declare-fun a_def_2_bit5 () Int)
(declare-fun a_def_1_bit5 () Int)
(declare-fun a_def_2_bit4 () Int)
(declare-fun a_def_1_bit4 () Int)
(declare-fun a_def_2_bit3 () Int)
(declare-fun a_def_1_bit3 () Int)
(declare-fun a_def_2_bit2 () Int)
(declare-fun a_def_1_bit2 () Int)
(declare-fun a_def_2_bit1 () Int)
(declare-fun a_def_1_bit1 () Int)
(declare-fun a_def_2_bit0 () Int)
(declare-fun a_def_1_bit0 () Int)
(declare-fun fresh_pf20_cmp_bit9 () Int)
(declare-fun fresh_pf19_cmp_bit8 () Int)
(declare-fun fresh_pf18_cmp_bit7 () Int)
(declare-fun fresh_pf17_cmp_bit6 () Int)
(declare-fun fresh_pf16_cmp_bit5 () Int)
(declare-fun fresh_pf15_cmp_bit4 () Int)
(declare-fun fresh_pf14_cmp_bit3 () Int)
(declare-fun fresh_pf13_cmp_bit2 () Int)
(declare-fun fresh_pf12_cmp_bit1 () Int)
(declare-fun fresh_pf11_cmp_bit0 () Int)
(declare-fun fresh_pf9_cmp_bit9 () Int)
(declare-fun fresh_pf8_cmp_bit8 () Int)
(declare-fun fresh_pf7_cmp_bit7 () Int)
(declare-fun fresh_pf6_cmp_bit6 () Int)
(declare-fun fresh_pf5_cmp_bit5 () Int)
(declare-fun fresh_pf4_cmp_bit4 () Int)
(declare-fun fresh_pf3_cmp_bit3 () Int)
(declare-fun fresh_pf2_cmp_bit2 () Int)
(declare-fun fresh_pf1_cmp_bit1 () Int)
(declare-fun fresh_pf0_cmp_bit0 () Int)
(define-fun let0 () Int fresh_pf21_cmp_bit10)
(define-fun let1 () Int fresh_pf10_cmp_bit10)
(define-fun let2 () Bool (= (mod (- let1 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let3 () Int b_def_2_bit9)
(define-fun let4 () Int b_def_1_bit9)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Int b_def_2_bit8)
(define-fun let7 () Int b_def_1_bit8)
(define-fun let8 () Bool (= (mod (- let7 let6) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Int b_def_2_bit7)
(define-fun let10 () Int b_def_1_bit7)
(define-fun let11 () Bool (= (mod (- let10 let9) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let12 () Int b_def_2_bit6)
(define-fun let13 () Int b_def_1_bit6)
(define-fun let14 () Bool (= (mod (- let13 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let15 () Int b_def_2_bit5)
(define-fun let16 () Int b_def_1_bit5)
(define-fun let17 () Bool (= (mod (- let16 let15) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let18 () Int b_def_2_bit4)
(define-fun let19 () Int b_def_1_bit4)
(define-fun let20 () Bool (= (mod (- let19 let18) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int b_def_2_bit3)
(define-fun let22 () Int b_def_1_bit3)
(define-fun let23 () Bool (= (mod (- let22 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let24 () Int b_def_2_bit2)
(define-fun let25 () Int b_def_1_bit2)
(define-fun let26 () Bool (= (mod (- let25 let24) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let27 () Int b_def_2_bit1)
(define-fun let28 () Int b_def_1_bit1)
(define-fun let29 () Bool (= (mod (- let28 let27) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let30 () Int b_def_2_bit0)
(define-fun let31 () Int b_def_1_bit0)
(define-fun let32 () Bool (= (mod (- let31 let30) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let33 () Bool (and let32 let29 let26 let23 let20 let17 let14 let11 let8 let5))
(define-fun let34 () Int a_def_2_bit9)
(define-fun let35 () Int a_def_1_bit9)
(define-fun let36 () Bool (= (mod (- let35 let34) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let37 () Int a_def_2_bit8)
(define-fun let38 () Int a_def_1_bit8)
(define-fun let39 () Bool (= (mod (- let38 let37) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let40 () Int a_def_2_bit7)
(define-fun let41 () Int a_def_1_bit7)
(define-fun let42 () Bool (= (mod (- let41 let40) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let43 () Int a_def_2_bit6)
(define-fun let44 () Int a_def_1_bit6)
(define-fun let45 () Bool (= (mod (- let44 let43) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Int a_def_2_bit5)
(define-fun let47 () Int a_def_1_bit5)
(define-fun let48 () Bool (= (mod (- let47 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let49 () Int a_def_2_bit4)
(define-fun let50 () Int a_def_1_bit4)
(define-fun let51 () Bool (= (mod (- let50 let49) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let52 () Int a_def_2_bit3)
(define-fun let53 () Int a_def_1_bit3)
(define-fun let54 () Bool (= (mod (- let53 let52) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let55 () Int a_def_2_bit2)
(define-fun let56 () Int a_def_1_bit2)
(define-fun let57 () Bool (= (mod (- let56 let55) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let58 () Int a_def_2_bit1)
(define-fun let59 () Int a_def_1_bit1)
(define-fun let60 () Bool (= (mod (- let59 let58) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let61 () Int a_def_2_bit0)
(define-fun let62 () Int a_def_1_bit0)
(define-fun let63 () Bool (= (mod (- let62 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let64 () Bool (and let63 let60 let57 let54 let51 let48 let45 let42 let39 let36))
(define-fun let65 () Bool (and let64 let33))
(define-fun let66 () Int 1024)
(define-fun let67 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184001)
(define-fun let68 () Int (* let3 let67))
(define-fun let69 () Int 256)
(define-fun let70 () Int (* let6 let69))
(define-fun let71 () Int 128)
(define-fun let72 () Int (* let9 let71))
(define-fun let73 () Int 64)
(define-fun let74 () Int (* let12 let73))
(define-fun let75 () Int 32)
(define-fun let76 () Int (* let15 let75))
(define-fun let77 () Int 16)
(define-fun let78 () Int (* let18 let77))
(define-fun let79 () Int 8)
(define-fun let80 () Int (* let21 let79))
(define-fun let81 () Int 4)
(define-fun let82 () Int (* let24 let81))
(define-fun let83 () Int 2)
(define-fun let84 () Int (* let27 let83))
(define-fun let85 () Int (+ let30 let84 let82 let80 let78 let76 let74 let72 let70 let68))
(define-fun let86 () Int (- let85))
(define-fun let87 () Int (* let34 let67))
(define-fun let88 () Int (* let37 let69))
(define-fun let89 () Int (* let40 let71))
(define-fun let90 () Int (* let43 let73))
(define-fun let91 () Int (* let46 let75))
(define-fun let92 () Int (* let49 let77))
(define-fun let93 () Int (* let52 let79))
(define-fun let94 () Int (* let55 let81))
(define-fun let95 () Int (* let58 let83))
(define-fun let96 () Int (+ let61 let95 let94 let93 let92 let91 let90 let89 let88 let87))
(define-fun let97 () Int (+ let96 let86 let66))
(define-fun let98 () Int (* let0 let66))
(define-fun let99 () Int 512)
(define-fun let100 () Int fresh_pf20_cmp_bit9)
(define-fun let101 () Int (* let100 let99))
(define-fun let102 () Int fresh_pf19_cmp_bit8)
(define-fun let103 () Int (* let102 let69))
(define-fun let104 () Int fresh_pf18_cmp_bit7)
(define-fun let105 () Int (* let104 let71))
(define-fun let106 () Int fresh_pf17_cmp_bit6)
(define-fun let107 () Int (* let106 let73))
(define-fun let108 () Int fresh_pf16_cmp_bit5)
(define-fun let109 () Int (* let108 let75))
(define-fun let110 () Int fresh_pf15_cmp_bit4)
(define-fun let111 () Int (* let110 let77))
(define-fun let112 () Int fresh_pf14_cmp_bit3)
(define-fun let113 () Int (* let112 let79))
(define-fun let114 () Int fresh_pf13_cmp_bit2)
(define-fun let115 () Int (* let114 let81))
(define-fun let116 () Int fresh_pf12_cmp_bit1)
(define-fun let117 () Int (* let116 let83))
(define-fun let118 () Int fresh_pf11_cmp_bit0)
(define-fun let119 () Int (+ let118 let117 let115 let113 let111 let109 let107 let105 let103 let101 let98))
(define-fun let120 () Bool (= (mod (- let119 let97) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let121 () Int (* let0 let0))
(define-fun let122 () Bool (= (mod (- let121 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let123 () Int (* let100 let100))
(define-fun let124 () Bool (= (mod (- let123 let100) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let125 () Int (* let102 let102))
(define-fun let126 () Bool (= (mod (- let125 let102) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let127 () Int (* let104 let104))
(define-fun let128 () Bool (= (mod (- let127 let104) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let129 () Int (* let106 let106))
(define-fun let130 () Bool (= (mod (- let129 let106) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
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
(define-fun let143 () Bool (and let142 let140 let138 let136 let134 let132 let130 let128 let126 let124 let122 let120))
(define-fun let144 () Int (* let4 let67))
(define-fun let145 () Int (* let7 let69))
(define-fun let146 () Int (* let10 let71))
(define-fun let147 () Int (* let13 let73))
(define-fun let148 () Int (* let16 let75))
(define-fun let149 () Int (* let19 let77))
(define-fun let150 () Int (* let22 let79))
(define-fun let151 () Int (* let25 let81))
(define-fun let152 () Int (* let28 let83))
(define-fun let153 () Int (+ let31 let152 let151 let150 let149 let148 let147 let146 let145 let144))
(define-fun let154 () Int (- let153))
(define-fun let155 () Int (* let35 let67))
(define-fun let156 () Int (* let38 let69))
(define-fun let157 () Int (* let41 let71))
(define-fun let158 () Int (* let44 let73))
(define-fun let159 () Int (* let47 let75))
(define-fun let160 () Int (* let50 let77))
(define-fun let161 () Int (* let53 let79))
(define-fun let162 () Int (* let56 let81))
(define-fun let163 () Int (* let59 let83))
(define-fun let164 () Int (+ let62 let163 let162 let161 let160 let159 let158 let157 let156 let155))
(define-fun let165 () Int (+ let164 let154 let66))
(define-fun let166 () Int (* let1 let66))
(define-fun let167 () Int fresh_pf9_cmp_bit9)
(define-fun let168 () Int (* let167 let99))
(define-fun let169 () Int fresh_pf8_cmp_bit8)
(define-fun let170 () Int (* let169 let69))
(define-fun let171 () Int fresh_pf7_cmp_bit7)
(define-fun let172 () Int (* let171 let71))
(define-fun let173 () Int fresh_pf6_cmp_bit6)
(define-fun let174 () Int (* let173 let73))
(define-fun let175 () Int fresh_pf5_cmp_bit5)
(define-fun let176 () Int (* let175 let75))
(define-fun let177 () Int fresh_pf4_cmp_bit4)
(define-fun let178 () Int (* let177 let77))
(define-fun let179 () Int fresh_pf3_cmp_bit3)
(define-fun let180 () Int (* let179 let79))
(define-fun let181 () Int fresh_pf2_cmp_bit2)
(define-fun let182 () Int (* let181 let81))
(define-fun let183 () Int fresh_pf1_cmp_bit1)
(define-fun let184 () Int (* let183 let83))
(define-fun let185 () Int fresh_pf0_cmp_bit0)
(define-fun let186 () Int (+ let185 let184 let182 let180 let178 let176 let174 let172 let170 let168 let166))
(define-fun let187 () Bool (= (mod (- let186 let165) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let188 () Int (* let1 let1))
(define-fun let189 () Bool (= (mod (- let188 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let190 () Int (* let167 let167))
(define-fun let191 () Bool (= (mod (- let190 let167) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let192 () Int (* let169 let169))
(define-fun let193 () Bool (= (mod (- let192 let169) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let194 () Int (* let171 let171))
(define-fun let195 () Bool (= (mod (- let194 let171) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let196 () Int (* let173 let173))
(define-fun let197 () Bool (= (mod (- let196 let173) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let198 () Int (* let175 let175))
(define-fun let199 () Bool (= (mod (- let198 let175) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let200 () Int (* let177 let177))
(define-fun let201 () Bool (= (mod (- let200 let177) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let202 () Int (* let179 let179))
(define-fun let203 () Bool (= (mod (- let202 let179) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let204 () Int (* let181 let181))
(define-fun let205 () Bool (= (mod (- let204 let181) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let206 () Int (* let183 let183))
(define-fun let207 () Bool (= (mod (- let206 let183) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let208 () Int (* let185 let185))
(define-fun let209 () Bool (= (mod (- let208 let185) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let210 () Bool (and let209 let207 let205 let203 let201 let199 let197 let195 let193 let191 let189 let187))
(define-fun let211 () Bool (and let210 let143 let65))
(define-fun let212 () Bool (=> let211 let2))
(define-fun let213 () Bool (not let212))
(define-fun let185!p () (Poly Int) (PConst fresh_pf0_cmp_bit0))
(define-fun let208!p () (Poly Int) (PMul let185!p let185!p))
(define-fun let183!p () (Poly Int) (PConst fresh_pf1_cmp_bit1))
(define-fun let206!p () (Poly Int) (PMul let183!p let183!p))
(define-fun let181!p () (Poly Int) (PConst fresh_pf2_cmp_bit2))
(define-fun let204!p () (Poly Int) (PMul let181!p let181!p))
(define-fun let179!p () (Poly Int) (PConst fresh_pf3_cmp_bit3))
(define-fun let202!p () (Poly Int) (PMul let179!p let179!p))
(define-fun let177!p () (Poly Int) (PConst fresh_pf4_cmp_bit4))
(define-fun let200!p () (Poly Int) (PMul let177!p let177!p))
(define-fun let175!p () (Poly Int) (PConst fresh_pf5_cmp_bit5))
(define-fun let198!p () (Poly Int) (PMul let175!p let175!p))
(define-fun let173!p () (Poly Int) (PConst fresh_pf6_cmp_bit6))
(define-fun let196!p () (Poly Int) (PMul let173!p let173!p))
(define-fun let171!p () (Poly Int) (PConst fresh_pf7_cmp_bit7))
(define-fun let194!p () (Poly Int) (PMul let171!p let171!p))
(define-fun let169!p () (Poly Int) (PConst fresh_pf8_cmp_bit8))
(define-fun let192!p () (Poly Int) (PMul let169!p let169!p))
(define-fun let167!p () (Poly Int) (PConst fresh_pf9_cmp_bit9))
(define-fun let190!p () (Poly Int) (PMul let167!p let167!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf10_cmp_bit10))
(define-fun let188!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let83!p () (Poly Int) (PConst 2))
(define-fun let184!p () (Poly Int) (PMul let183!p let83!p))
(define-fun let81!p () (Poly Int) (PConst 4))
(define-fun let182!p () (Poly Int) (PMul let181!p let81!p))
(define-fun let79!p () (Poly Int) (PConst 8))
(define-fun let180!p () (Poly Int) (PMul let179!p let79!p))
(define-fun let77!p () (Poly Int) (PConst 16))
(define-fun let178!p () (Poly Int) (PMul let177!p let77!p))
(define-fun let75!p () (Poly Int) (PConst 32))
(define-fun let176!p () (Poly Int) (PMul let175!p let75!p))
(define-fun let73!p () (Poly Int) (PConst 64))
(define-fun let174!p () (Poly Int) (PMul let173!p let73!p))
(define-fun let71!p () (Poly Int) (PConst 128))
(define-fun let172!p () (Poly Int) (PMul let171!p let71!p))
(define-fun let69!p () (Poly Int) (PConst 256))
(define-fun let170!p () (Poly Int) (PMul let169!p let69!p))
(define-fun let99!p () (Poly Int) (PConst 512))
(define-fun let168!p () (Poly Int) (PMul let167!p let99!p))
(define-fun let66!p () (Poly Int) (PConst 1024))
(define-fun let166!p () (Poly Int) (PMul let1!p let66!p))
(define-fun let186!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let185!p let184!p) let182!p) let180!p) let178!p) let176!p) let174!p) let172!p) let170!p) let168!p) let166!p))
(define-fun let62!p () (Poly Int) (PConst a_def_1_bit0))
(define-fun let59!p () (Poly Int) (PConst a_def_1_bit1))
(define-fun let163!p () (Poly Int) (PMul let59!p let83!p))
(define-fun let56!p () (Poly Int) (PConst a_def_1_bit2))
(define-fun let162!p () (Poly Int) (PMul let56!p let81!p))
(define-fun let53!p () (Poly Int) (PConst a_def_1_bit3))
(define-fun let161!p () (Poly Int) (PMul let53!p let79!p))
(define-fun let50!p () (Poly Int) (PConst a_def_1_bit4))
(define-fun let160!p () (Poly Int) (PMul let50!p let77!p))
(define-fun let47!p () (Poly Int) (PConst a_def_1_bit5))
(define-fun let159!p () (Poly Int) (PMul let47!p let75!p))
(define-fun let44!p () (Poly Int) (PConst a_def_1_bit6))
(define-fun let158!p () (Poly Int) (PMul let44!p let73!p))
(define-fun let41!p () (Poly Int) (PConst a_def_1_bit7))
(define-fun let157!p () (Poly Int) (PMul let41!p let71!p))
(define-fun let38!p () (Poly Int) (PConst a_def_1_bit8))
(define-fun let156!p () (Poly Int) (PMul let38!p let69!p))
(define-fun let35!p () (Poly Int) (PConst a_def_1_bit9))
(define-fun let67!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184001))
(define-fun let155!p () (Poly Int) (PMul let35!p let67!p))
(define-fun let164!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let62!p let163!p) let162!p) let161!p) let160!p) let159!p) let158!p) let157!p) let156!p) let155!p))
(define-fun let31!p () (Poly Int) (PConst b_def_1_bit0))
(define-fun let28!p () (Poly Int) (PConst b_def_1_bit1))
(define-fun let152!p () (Poly Int) (PMul let28!p let83!p))
(define-fun let25!p () (Poly Int) (PConst b_def_1_bit2))
(define-fun let151!p () (Poly Int) (PMul let25!p let81!p))
(define-fun let22!p () (Poly Int) (PConst b_def_1_bit3))
(define-fun let150!p () (Poly Int) (PMul let22!p let79!p))
(define-fun let19!p () (Poly Int) (PConst b_def_1_bit4))
(define-fun let149!p () (Poly Int) (PMul let19!p let77!p))
(define-fun let16!p () (Poly Int) (PConst b_def_1_bit5))
(define-fun let148!p () (Poly Int) (PMul let16!p let75!p))
(define-fun let13!p () (Poly Int) (PConst b_def_1_bit6))
(define-fun let147!p () (Poly Int) (PMul let13!p let73!p))
(define-fun let10!p () (Poly Int) (PConst b_def_1_bit7))
(define-fun let146!p () (Poly Int) (PMul let10!p let71!p))
(define-fun let7!p () (Poly Int) (PConst b_def_1_bit8))
(define-fun let145!p () (Poly Int) (PMul let7!p let69!p))
(define-fun let4!p () (Poly Int) (PConst b_def_1_bit9))
(define-fun let144!p () (Poly Int) (PMul let4!p let67!p))
(define-fun let153!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let31!p let152!p) let151!p) let150!p) let149!p) let148!p) let147!p) let146!p) let145!p) let144!p))
(define-fun let154!p () (Poly Int) (PNeg let153!p))
(define-fun let165!p () (Poly Int) (PAdd (PAdd let164!p let154!p) let66!p))
(define-fun let118!p () (Poly Int) (PConst fresh_pf11_cmp_bit0))
(define-fun let141!p () (Poly Int) (PMul let118!p let118!p))
(define-fun let116!p () (Poly Int) (PConst fresh_pf12_cmp_bit1))
(define-fun let139!p () (Poly Int) (PMul let116!p let116!p))
(define-fun let114!p () (Poly Int) (PConst fresh_pf13_cmp_bit2))
(define-fun let137!p () (Poly Int) (PMul let114!p let114!p))
(define-fun let112!p () (Poly Int) (PConst fresh_pf14_cmp_bit3))
(define-fun let135!p () (Poly Int) (PMul let112!p let112!p))
(define-fun let110!p () (Poly Int) (PConst fresh_pf15_cmp_bit4))
(define-fun let133!p () (Poly Int) (PMul let110!p let110!p))
(define-fun let108!p () (Poly Int) (PConst fresh_pf16_cmp_bit5))
(define-fun let131!p () (Poly Int) (PMul let108!p let108!p))
(define-fun let106!p () (Poly Int) (PConst fresh_pf17_cmp_bit6))
(define-fun let129!p () (Poly Int) (PMul let106!p let106!p))
(define-fun let104!p () (Poly Int) (PConst fresh_pf18_cmp_bit7))
(define-fun let127!p () (Poly Int) (PMul let104!p let104!p))
(define-fun let102!p () (Poly Int) (PConst fresh_pf19_cmp_bit8))
(define-fun let125!p () (Poly Int) (PMul let102!p let102!p))
(define-fun let100!p () (Poly Int) (PConst fresh_pf20_cmp_bit9))
(define-fun let123!p () (Poly Int) (PMul let100!p let100!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf21_cmp_bit10))
(define-fun let121!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let117!p () (Poly Int) (PMul let116!p let83!p))
(define-fun let115!p () (Poly Int) (PMul let114!p let81!p))
(define-fun let113!p () (Poly Int) (PMul let112!p let79!p))
(define-fun let111!p () (Poly Int) (PMul let110!p let77!p))
(define-fun let109!p () (Poly Int) (PMul let108!p let75!p))
(define-fun let107!p () (Poly Int) (PMul let106!p let73!p))
(define-fun let105!p () (Poly Int) (PMul let104!p let71!p))
(define-fun let103!p () (Poly Int) (PMul let102!p let69!p))
(define-fun let101!p () (Poly Int) (PMul let100!p let99!p))
(define-fun let98!p () (Poly Int) (PMul let0!p let66!p))
(define-fun let119!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let118!p let117!p) let115!p) let113!p) let111!p) let109!p) let107!p) let105!p) let103!p) let101!p) let98!p))
(define-fun let61!p () (Poly Int) (PConst a_def_2_bit0))
(define-fun let58!p () (Poly Int) (PConst a_def_2_bit1))
(define-fun let95!p () (Poly Int) (PMul let58!p let83!p))
(define-fun let55!p () (Poly Int) (PConst a_def_2_bit2))
(define-fun let94!p () (Poly Int) (PMul let55!p let81!p))
(define-fun let52!p () (Poly Int) (PConst a_def_2_bit3))
(define-fun let93!p () (Poly Int) (PMul let52!p let79!p))
(define-fun let49!p () (Poly Int) (PConst a_def_2_bit4))
(define-fun let92!p () (Poly Int) (PMul let49!p let77!p))
(define-fun let46!p () (Poly Int) (PConst a_def_2_bit5))
(define-fun let91!p () (Poly Int) (PMul let46!p let75!p))
(define-fun let43!p () (Poly Int) (PConst a_def_2_bit6))
(define-fun let90!p () (Poly Int) (PMul let43!p let73!p))
(define-fun let40!p () (Poly Int) (PConst a_def_2_bit7))
(define-fun let89!p () (Poly Int) (PMul let40!p let71!p))
(define-fun let37!p () (Poly Int) (PConst a_def_2_bit8))
(define-fun let88!p () (Poly Int) (PMul let37!p let69!p))
(define-fun let34!p () (Poly Int) (PConst a_def_2_bit9))
(define-fun let87!p () (Poly Int) (PMul let34!p let67!p))
(define-fun let96!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let61!p let95!p) let94!p) let93!p) let92!p) let91!p) let90!p) let89!p) let88!p) let87!p))
(define-fun let30!p () (Poly Int) (PConst b_def_2_bit0))
(define-fun let27!p () (Poly Int) (PConst b_def_2_bit1))
(define-fun let84!p () (Poly Int) (PMul let27!p let83!p))
(define-fun let24!p () (Poly Int) (PConst b_def_2_bit2))
(define-fun let82!p () (Poly Int) (PMul let24!p let81!p))
(define-fun let21!p () (Poly Int) (PConst b_def_2_bit3))
(define-fun let80!p () (Poly Int) (PMul let21!p let79!p))
(define-fun let18!p () (Poly Int) (PConst b_def_2_bit4))
(define-fun let78!p () (Poly Int) (PMul let18!p let77!p))
(define-fun let15!p () (Poly Int) (PConst b_def_2_bit5))
(define-fun let76!p () (Poly Int) (PMul let15!p let75!p))
(define-fun let12!p () (Poly Int) (PConst b_def_2_bit6))
(define-fun let74!p () (Poly Int) (PMul let12!p let73!p))
(define-fun let9!p () (Poly Int) (PConst b_def_2_bit7))
(define-fun let72!p () (Poly Int) (PMul let9!p let71!p))
(define-fun let6!p () (Poly Int) (PConst b_def_2_bit8))
(define-fun let70!p () (Poly Int) (PMul let6!p let69!p))
(define-fun let3!p () (Poly Int) (PConst b_def_2_bit9))
(define-fun let68!p () (Poly Int) (PMul let3!p let67!p))
(define-fun let85!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let30!p let84!p) let82!p) let80!p) let78!p) let76!p) let74!p) let72!p) let70!p) let68!p))
(define-fun let86!p () (Poly Int) (PNeg let85!p))
(define-fun let97!p () (Poly Int) (PAdd (PAdd let96!p let86!p) let66!p))
; native part
(assert (>= fresh_pf21_cmp_bit10 0)) ; native 0
(assert (< fresh_pf21_cmp_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf10_cmp_bit10 0)) ; native 2
(assert (< fresh_pf10_cmp_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= b_def_2_bit9 0)) ; native 4
(assert (< b_def_2_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= b_def_1_bit9 0)) ; native 6
(assert (< b_def_1_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= b_def_2_bit8 0)) ; native 8
(assert (< b_def_2_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= b_def_1_bit8 0)) ; native 10
(assert (< b_def_1_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= b_def_2_bit7 0)) ; native 12
(assert (< b_def_2_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= b_def_1_bit7 0)) ; native 14
(assert (< b_def_1_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= b_def_2_bit6 0)) ; native 16
(assert (< b_def_2_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= b_def_1_bit6 0)) ; native 18
(assert (< b_def_1_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= b_def_2_bit5 0)) ; native 20
(assert (< b_def_2_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= b_def_1_bit5 0)) ; native 22
(assert (< b_def_1_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= b_def_2_bit4 0)) ; native 24
(assert (< b_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= b_def_1_bit4 0)) ; native 26
(assert (< b_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= b_def_2_bit3 0)) ; native 28
(assert (< b_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= b_def_1_bit3 0)) ; native 30
(assert (< b_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= b_def_2_bit2 0)) ; native 32
(assert (< b_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= b_def_1_bit2 0)) ; native 34
(assert (< b_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= b_def_2_bit1 0)) ; native 36
(assert (< b_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= b_def_1_bit1 0)) ; native 38
(assert (< b_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= b_def_2_bit0 0)) ; native 40
(assert (< b_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= b_def_1_bit0 0)) ; native 42
(assert (< b_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= a_def_2_bit9 0)) ; native 44
(assert (< a_def_2_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= a_def_1_bit9 0)) ; native 46
(assert (< a_def_1_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= a_def_2_bit8 0)) ; native 48
(assert (< a_def_2_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= a_def_1_bit8 0)) ; native 50
(assert (< a_def_1_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= a_def_2_bit7 0)) ; native 52
(assert (< a_def_2_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= a_def_1_bit7 0)) ; native 54
(assert (< a_def_1_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= a_def_2_bit6 0)) ; native 56
(assert (< a_def_2_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= a_def_1_bit6 0)) ; native 58
(assert (< a_def_1_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= a_def_2_bit5 0)) ; native 60
(assert (< a_def_2_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= a_def_1_bit5 0)) ; native 62
(assert (< a_def_1_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= a_def_2_bit4 0)) ; native 64
(assert (< a_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= a_def_1_bit4 0)) ; native 66
(assert (< a_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= a_def_2_bit3 0)) ; native 68
(assert (< a_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= a_def_1_bit3 0)) ; native 70
(assert (< a_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= a_def_2_bit2 0)) ; native 72
(assert (< a_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= a_def_1_bit2 0)) ; native 74
(assert (< a_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert (>= a_def_2_bit1 0)) ; native 76
(assert (< a_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 77
(assert (>= a_def_1_bit1 0)) ; native 78
(assert (< a_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 79
(assert (>= a_def_2_bit0 0)) ; native 80
(assert (< a_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 81
(assert (>= a_def_1_bit0 0)) ; native 82
(assert (< a_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 83
(assert (>= fresh_pf20_cmp_bit9 0)) ; native 84
(assert (< fresh_pf20_cmp_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 85
(assert (>= fresh_pf19_cmp_bit8 0)) ; native 86
(assert (< fresh_pf19_cmp_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 87
(assert (>= fresh_pf18_cmp_bit7 0)) ; native 88
(assert (< fresh_pf18_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 89
(assert (>= fresh_pf17_cmp_bit6 0)) ; native 90
(assert (< fresh_pf17_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 91
(assert (>= fresh_pf16_cmp_bit5 0)) ; native 92
(assert (< fresh_pf16_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 93
(assert (>= fresh_pf15_cmp_bit4 0)) ; native 94
(assert (< fresh_pf15_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 95
(assert (>= fresh_pf14_cmp_bit3 0)) ; native 96
(assert (< fresh_pf14_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 97
(assert (>= fresh_pf13_cmp_bit2 0)) ; native 98
(assert (< fresh_pf13_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 99
(assert (>= fresh_pf12_cmp_bit1 0)) ; native 100
(assert (< fresh_pf12_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 101
(assert (>= fresh_pf11_cmp_bit0 0)) ; native 102
(assert (< fresh_pf11_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 103
(assert (>= fresh_pf9_cmp_bit9 0)) ; native 104
(assert (< fresh_pf9_cmp_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 105
(assert (>= fresh_pf8_cmp_bit8 0)) ; native 106
(assert (< fresh_pf8_cmp_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 107
(assert (>= fresh_pf7_cmp_bit7 0)) ; native 108
(assert (< fresh_pf7_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 109
(assert (>= fresh_pf6_cmp_bit6 0)) ; native 110
(assert (< fresh_pf6_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 111
(assert (>= fresh_pf5_cmp_bit5 0)) ; native 112
(assert (< fresh_pf5_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 113
(assert (>= fresh_pf4_cmp_bit4 0)) ; native 114
(assert (< fresh_pf4_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 115
(assert (>= fresh_pf3_cmp_bit3 0)) ; native 116
(assert (< fresh_pf3_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 117
(assert (>= fresh_pf2_cmp_bit2 0)) ; native 118
(assert (< fresh_pf2_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 119
(assert (>= fresh_pf1_cmp_bit1 0)) ; native 120
(assert (< fresh_pf1_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 121
(assert (>= fresh_pf0_cmp_bit0 0)) ; native 122
(assert (< fresh_pf0_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 123
(assert let209) ; native 124
(assert let207) ; native 125
(assert let205) ; native 126
(assert let203) ; native 127
(assert let201) ; native 128
(assert let199) ; native 129
(assert let197) ; native 130
(assert let195) ; native 131
(assert let193) ; native 132
(assert let191) ; native 133
(assert let189) ; native 134
(assert let187) ; native 135
(assert let142) ; native 136
(assert let140) ; native 137
(assert let138) ; native 138
(assert let136) ; native 139
(assert let134) ; native 140
(assert let132) ; native 141
(assert let130) ; native 142
(assert let128) ; native 143
(assert let126) ; native 144
(assert let124) ; native 145
(assert let122) ; native 146
(assert let120) ; native 147
(assert let63) ; native 148
(assert let60) ; native 149
(assert let57) ; native 150
(assert let54) ; native 151
(assert let51) ; native 152
(assert let48) ; native 153
(assert let45) ; native 154
(assert let42) ; native 155
(assert let39) ; native 156
(assert let36) ; native 157
(assert let32) ; native 158
(assert let29) ; native 159
(assert let26) ; native 160
(assert let23) ; native 161
(assert let20) ; native 162
(assert let17) ; native 163
(assert let14) ; native 164
(assert let11) ; native 165
(assert let8) ; native 166
(assert let5) ; native 167
(assert (not let2)) ; native 168
; algebraic part
(assert (eqmodP1 let208!p let185!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 124
(assert (eqmodP1 let206!p let183!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 125
(assert (eqmodP1 let204!p let181!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 126
(assert (eqmodP1 let202!p let179!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 127
(assert (eqmodP1 let200!p let177!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 128
(assert (eqmodP1 let198!p let175!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 129
(assert (eqmodP1 let196!p let173!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 130
(assert (eqmodP1 let194!p let171!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 131
(assert (eqmodP1 let192!p let169!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 132
(assert (eqmodP1 let190!p let167!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 133
(assert (eqmodP1 let188!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 134
(assert (eqmodP1 let186!p let165!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 135
(assert (eqmodP1 let141!p let118!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 136
(assert (eqmodP1 let139!p let116!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 137
(assert (eqmodP1 let137!p let114!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 138
(assert (eqmodP1 let135!p let112!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 139
(assert (eqmodP1 let133!p let110!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 140
(assert (eqmodP1 let131!p let108!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 141
(assert (eqmodP1 let129!p let106!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 142
(assert (eqmodP1 let127!p let104!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 143
(assert (eqmodP1 let125!p let102!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 144
(assert (eqmodP1 let123!p let100!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 145
(assert (eqmodP1 let121!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 146
(assert (eqmodP1 let119!p let97!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 147
(assert (eqmodP1 let62!p let61!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 148
(assert (eqmodP1 let59!p let58!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 149
(assert (eqmodP1 let56!p let55!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 150
(assert (eqmodP1 let53!p let52!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 151
(assert (eqmodP1 let50!p let49!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 152
(assert (eqmodP1 let47!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 153
(assert (eqmodP1 let44!p let43!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 154
(assert (eqmodP1 let41!p let40!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 155
(assert (eqmodP1 let38!p let37!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 156
(assert (eqmodP1 let35!p let34!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 157
(assert (eqmodP1 let31!p let30!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 158
(assert (eqmodP1 let28!p let27!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 159
(assert (eqmodP1 let25!p let24!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 160
(assert (eqmodP1 let22!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 161
(assert (eqmodP1 let19!p let18!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 162
(assert (eqmodP1 let16!p let15!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 163
(assert (eqmodP1 let13!p let12!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 164
(assert (eqmodP1 let10!p let9!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 165
(assert (eqmodP1 let7!p let6!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 166
(assert (eqmodP1 let4!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 167
(assert (not (eqmodP1 let1!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 168
(check-sat)
(exit)
