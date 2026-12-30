; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvsgt_11.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 48/48/48/48 disj 0/0/0/0 neg 1/1/1/1 other 136/0/136/0; selectors 0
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
(declare-fun fresh_pf23_cmp_bit11 () Int)
(declare-fun fresh_pf11_cmp_bit11 () Int)
(declare-fun b_def_2_bit10 () Int)
(declare-fun b_def_1_bit10 () Int)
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
(declare-fun a_def_2_bit10 () Int)
(declare-fun a_def_1_bit10 () Int)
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
(declare-fun fresh_pf22_cmp_bit10 () Int)
(declare-fun fresh_pf21_cmp_bit9 () Int)
(declare-fun fresh_pf20_cmp_bit8 () Int)
(declare-fun fresh_pf19_cmp_bit7 () Int)
(declare-fun fresh_pf18_cmp_bit6 () Int)
(declare-fun fresh_pf17_cmp_bit5 () Int)
(declare-fun fresh_pf16_cmp_bit4 () Int)
(declare-fun fresh_pf15_cmp_bit3 () Int)
(declare-fun fresh_pf14_cmp_bit2 () Int)
(declare-fun fresh_pf13_cmp_bit1 () Int)
(declare-fun fresh_pf12_cmp_bit0 () Int)
(declare-fun fresh_pf10_cmp_bit10 () Int)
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
(define-fun let0 () Int fresh_pf23_cmp_bit11)
(define-fun let1 () Int fresh_pf11_cmp_bit11)
(define-fun let2 () Bool (= (mod (- let1 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let3 () Int b_def_2_bit10)
(define-fun let4 () Int b_def_1_bit10)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Int b_def_2_bit9)
(define-fun let7 () Int b_def_1_bit9)
(define-fun let8 () Bool (= (mod (- let7 let6) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Int b_def_2_bit8)
(define-fun let10 () Int b_def_1_bit8)
(define-fun let11 () Bool (= (mod (- let10 let9) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let12 () Int b_def_2_bit7)
(define-fun let13 () Int b_def_1_bit7)
(define-fun let14 () Bool (= (mod (- let13 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let15 () Int b_def_2_bit6)
(define-fun let16 () Int b_def_1_bit6)
(define-fun let17 () Bool (= (mod (- let16 let15) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let18 () Int b_def_2_bit5)
(define-fun let19 () Int b_def_1_bit5)
(define-fun let20 () Bool (= (mod (- let19 let18) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int b_def_2_bit4)
(define-fun let22 () Int b_def_1_bit4)
(define-fun let23 () Bool (= (mod (- let22 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let24 () Int b_def_2_bit3)
(define-fun let25 () Int b_def_1_bit3)
(define-fun let26 () Bool (= (mod (- let25 let24) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let27 () Int b_def_2_bit2)
(define-fun let28 () Int b_def_1_bit2)
(define-fun let29 () Bool (= (mod (- let28 let27) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let30 () Int b_def_2_bit1)
(define-fun let31 () Int b_def_1_bit1)
(define-fun let32 () Bool (= (mod (- let31 let30) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let33 () Int b_def_2_bit0)
(define-fun let34 () Int b_def_1_bit0)
(define-fun let35 () Bool (= (mod (- let34 let33) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let36 () Bool (and let35 let32 let29 let26 let23 let20 let17 let14 let11 let8 let5))
(define-fun let37 () Int a_def_2_bit10)
(define-fun let38 () Int a_def_1_bit10)
(define-fun let39 () Bool (= (mod (- let38 let37) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let40 () Int a_def_2_bit9)
(define-fun let41 () Int a_def_1_bit9)
(define-fun let42 () Bool (= (mod (- let41 let40) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let43 () Int a_def_2_bit8)
(define-fun let44 () Int a_def_1_bit8)
(define-fun let45 () Bool (= (mod (- let44 let43) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Int a_def_2_bit7)
(define-fun let47 () Int a_def_1_bit7)
(define-fun let48 () Bool (= (mod (- let47 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let49 () Int a_def_2_bit6)
(define-fun let50 () Int a_def_1_bit6)
(define-fun let51 () Bool (= (mod (- let50 let49) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let52 () Int a_def_2_bit5)
(define-fun let53 () Int a_def_1_bit5)
(define-fun let54 () Bool (= (mod (- let53 let52) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let55 () Int a_def_2_bit4)
(define-fun let56 () Int a_def_1_bit4)
(define-fun let57 () Bool (= (mod (- let56 let55) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let58 () Int a_def_2_bit3)
(define-fun let59 () Int a_def_1_bit3)
(define-fun let60 () Bool (= (mod (- let59 let58) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let61 () Int a_def_2_bit2)
(define-fun let62 () Int a_def_1_bit2)
(define-fun let63 () Bool (= (mod (- let62 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let64 () Int a_def_2_bit1)
(define-fun let65 () Int a_def_1_bit1)
(define-fun let66 () Bool (= (mod (- let65 let64) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let67 () Int a_def_2_bit0)
(define-fun let68 () Int a_def_1_bit0)
(define-fun let69 () Bool (= (mod (- let68 let67) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let70 () Bool (and let69 let66 let63 let60 let57 let54 let51 let48 let45 let42 let39))
(define-fun let71 () Bool (and let70 let36))
(define-fun let72 () Int 2047)
(define-fun let73 () Int 52435875175126190479447740508185965837690552500527637822603658699938581183489)
(define-fun let74 () Int (* let3 let73))
(define-fun let75 () Int 512)
(define-fun let76 () Int (* let6 let75))
(define-fun let77 () Int 256)
(define-fun let78 () Int (* let9 let77))
(define-fun let79 () Int 128)
(define-fun let80 () Int (* let12 let79))
(define-fun let81 () Int 64)
(define-fun let82 () Int (* let15 let81))
(define-fun let83 () Int 32)
(define-fun let84 () Int (* let18 let83))
(define-fun let85 () Int 16)
(define-fun let86 () Int (* let21 let85))
(define-fun let87 () Int 8)
(define-fun let88 () Int (* let24 let87))
(define-fun let89 () Int 4)
(define-fun let90 () Int (* let27 let89))
(define-fun let91 () Int 2)
(define-fun let92 () Int (* let30 let91))
(define-fun let93 () Int (+ let33 let92 let90 let88 let86 let84 let82 let80 let78 let76 let74))
(define-fun let94 () Int (- let93))
(define-fun let95 () Int (* let37 let73))
(define-fun let96 () Int (* let40 let75))
(define-fun let97 () Int (* let43 let77))
(define-fun let98 () Int (* let46 let79))
(define-fun let99 () Int (* let49 let81))
(define-fun let100 () Int (* let52 let83))
(define-fun let101 () Int (* let55 let85))
(define-fun let102 () Int (* let58 let87))
(define-fun let103 () Int (* let61 let89))
(define-fun let104 () Int (* let64 let91))
(define-fun let105 () Int (+ let67 let104 let103 let102 let101 let100 let99 let98 let97 let96 let95))
(define-fun let106 () Int (+ let105 let94 let72))
(define-fun let107 () Int 2048)
(define-fun let108 () Int (* let0 let107))
(define-fun let109 () Int 1024)
(define-fun let110 () Int fresh_pf22_cmp_bit10)
(define-fun let111 () Int (* let110 let109))
(define-fun let112 () Int fresh_pf21_cmp_bit9)
(define-fun let113 () Int (* let112 let75))
(define-fun let114 () Int fresh_pf20_cmp_bit8)
(define-fun let115 () Int (* let114 let77))
(define-fun let116 () Int fresh_pf19_cmp_bit7)
(define-fun let117 () Int (* let116 let79))
(define-fun let118 () Int fresh_pf18_cmp_bit6)
(define-fun let119 () Int (* let118 let81))
(define-fun let120 () Int fresh_pf17_cmp_bit5)
(define-fun let121 () Int (* let120 let83))
(define-fun let122 () Int fresh_pf16_cmp_bit4)
(define-fun let123 () Int (* let122 let85))
(define-fun let124 () Int fresh_pf15_cmp_bit3)
(define-fun let125 () Int (* let124 let87))
(define-fun let126 () Int fresh_pf14_cmp_bit2)
(define-fun let127 () Int (* let126 let89))
(define-fun let128 () Int fresh_pf13_cmp_bit1)
(define-fun let129 () Int (* let128 let91))
(define-fun let130 () Int fresh_pf12_cmp_bit0)
(define-fun let131 () Int (+ let130 let129 let127 let125 let123 let121 let119 let117 let115 let113 let111 let108))
(define-fun let132 () Bool (= (mod (- let131 let106) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let133 () Int (* let0 let0))
(define-fun let134 () Bool (= (mod (- let133 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let135 () Int (* let110 let110))
(define-fun let136 () Bool (= (mod (- let135 let110) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let137 () Int (* let112 let112))
(define-fun let138 () Bool (= (mod (- let137 let112) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let139 () Int (* let114 let114))
(define-fun let140 () Bool (= (mod (- let139 let114) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let141 () Int (* let116 let116))
(define-fun let142 () Bool (= (mod (- let141 let116) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let143 () Int (* let118 let118))
(define-fun let144 () Bool (= (mod (- let143 let118) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let145 () Int (* let120 let120))
(define-fun let146 () Bool (= (mod (- let145 let120) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let147 () Int (* let122 let122))
(define-fun let148 () Bool (= (mod (- let147 let122) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let149 () Int (* let124 let124))
(define-fun let150 () Bool (= (mod (- let149 let124) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let151 () Int (* let126 let126))
(define-fun let152 () Bool (= (mod (- let151 let126) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let153 () Int (* let128 let128))
(define-fun let154 () Bool (= (mod (- let153 let128) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let155 () Int (* let130 let130))
(define-fun let156 () Bool (= (mod (- let155 let130) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let157 () Bool (and let156 let154 let152 let150 let148 let146 let144 let142 let140 let138 let136 let134 let132))
(define-fun let158 () Int (* let4 let73))
(define-fun let159 () Int (* let7 let75))
(define-fun let160 () Int (* let10 let77))
(define-fun let161 () Int (* let13 let79))
(define-fun let162 () Int (* let16 let81))
(define-fun let163 () Int (* let19 let83))
(define-fun let164 () Int (* let22 let85))
(define-fun let165 () Int (* let25 let87))
(define-fun let166 () Int (* let28 let89))
(define-fun let167 () Int (* let31 let91))
(define-fun let168 () Int (+ let34 let167 let166 let165 let164 let163 let162 let161 let160 let159 let158))
(define-fun let169 () Int (- let168))
(define-fun let170 () Int (* let38 let73))
(define-fun let171 () Int (* let41 let75))
(define-fun let172 () Int (* let44 let77))
(define-fun let173 () Int (* let47 let79))
(define-fun let174 () Int (* let50 let81))
(define-fun let175 () Int (* let53 let83))
(define-fun let176 () Int (* let56 let85))
(define-fun let177 () Int (* let59 let87))
(define-fun let178 () Int (* let62 let89))
(define-fun let179 () Int (* let65 let91))
(define-fun let180 () Int (+ let68 let179 let178 let177 let176 let175 let174 let173 let172 let171 let170))
(define-fun let181 () Int (+ let180 let169 let72))
(define-fun let182 () Int (* let1 let107))
(define-fun let183 () Int fresh_pf10_cmp_bit10)
(define-fun let184 () Int (* let183 let109))
(define-fun let185 () Int fresh_pf9_cmp_bit9)
(define-fun let186 () Int (* let185 let75))
(define-fun let187 () Int fresh_pf8_cmp_bit8)
(define-fun let188 () Int (* let187 let77))
(define-fun let189 () Int fresh_pf7_cmp_bit7)
(define-fun let190 () Int (* let189 let79))
(define-fun let191 () Int fresh_pf6_cmp_bit6)
(define-fun let192 () Int (* let191 let81))
(define-fun let193 () Int fresh_pf5_cmp_bit5)
(define-fun let194 () Int (* let193 let83))
(define-fun let195 () Int fresh_pf4_cmp_bit4)
(define-fun let196 () Int (* let195 let85))
(define-fun let197 () Int fresh_pf3_cmp_bit3)
(define-fun let198 () Int (* let197 let87))
(define-fun let199 () Int fresh_pf2_cmp_bit2)
(define-fun let200 () Int (* let199 let89))
(define-fun let201 () Int fresh_pf1_cmp_bit1)
(define-fun let202 () Int (* let201 let91))
(define-fun let203 () Int fresh_pf0_cmp_bit0)
(define-fun let204 () Int (+ let203 let202 let200 let198 let196 let194 let192 let190 let188 let186 let184 let182))
(define-fun let205 () Bool (= (mod (- let204 let181) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let206 () Int (* let1 let1))
(define-fun let207 () Bool (= (mod (- let206 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let208 () Int (* let183 let183))
(define-fun let209 () Bool (= (mod (- let208 let183) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let210 () Int (* let185 let185))
(define-fun let211 () Bool (= (mod (- let210 let185) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let212 () Int (* let187 let187))
(define-fun let213 () Bool (= (mod (- let212 let187) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let214 () Int (* let189 let189))
(define-fun let215 () Bool (= (mod (- let214 let189) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let216 () Int (* let191 let191))
(define-fun let217 () Bool (= (mod (- let216 let191) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let218 () Int (* let193 let193))
(define-fun let219 () Bool (= (mod (- let218 let193) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let220 () Int (* let195 let195))
(define-fun let221 () Bool (= (mod (- let220 let195) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let222 () Int (* let197 let197))
(define-fun let223 () Bool (= (mod (- let222 let197) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let224 () Int (* let199 let199))
(define-fun let225 () Bool (= (mod (- let224 let199) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let226 () Int (* let201 let201))
(define-fun let227 () Bool (= (mod (- let226 let201) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let228 () Int (* let203 let203))
(define-fun let229 () Bool (= (mod (- let228 let203) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let230 () Bool (and let229 let227 let225 let223 let221 let219 let217 let215 let213 let211 let209 let207 let205))
(define-fun let231 () Bool (and let230 let157 let71))
(define-fun let232 () Bool (=> let231 let2))
(define-fun let233 () Bool (not let232))
(define-fun let203!p () (Poly Int) (PConst fresh_pf0_cmp_bit0))
(define-fun let228!p () (Poly Int) (PMul let203!p let203!p))
(define-fun let201!p () (Poly Int) (PConst fresh_pf1_cmp_bit1))
(define-fun let226!p () (Poly Int) (PMul let201!p let201!p))
(define-fun let199!p () (Poly Int) (PConst fresh_pf2_cmp_bit2))
(define-fun let224!p () (Poly Int) (PMul let199!p let199!p))
(define-fun let197!p () (Poly Int) (PConst fresh_pf3_cmp_bit3))
(define-fun let222!p () (Poly Int) (PMul let197!p let197!p))
(define-fun let195!p () (Poly Int) (PConst fresh_pf4_cmp_bit4))
(define-fun let220!p () (Poly Int) (PMul let195!p let195!p))
(define-fun let193!p () (Poly Int) (PConst fresh_pf5_cmp_bit5))
(define-fun let218!p () (Poly Int) (PMul let193!p let193!p))
(define-fun let191!p () (Poly Int) (PConst fresh_pf6_cmp_bit6))
(define-fun let216!p () (Poly Int) (PMul let191!p let191!p))
(define-fun let189!p () (Poly Int) (PConst fresh_pf7_cmp_bit7))
(define-fun let214!p () (Poly Int) (PMul let189!p let189!p))
(define-fun let187!p () (Poly Int) (PConst fresh_pf8_cmp_bit8))
(define-fun let212!p () (Poly Int) (PMul let187!p let187!p))
(define-fun let185!p () (Poly Int) (PConst fresh_pf9_cmp_bit9))
(define-fun let210!p () (Poly Int) (PMul let185!p let185!p))
(define-fun let183!p () (Poly Int) (PConst fresh_pf10_cmp_bit10))
(define-fun let208!p () (Poly Int) (PMul let183!p let183!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf11_cmp_bit11))
(define-fun let206!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let91!p () (Poly Int) (PConst 2))
(define-fun let202!p () (Poly Int) (PMul let201!p let91!p))
(define-fun let89!p () (Poly Int) (PConst 4))
(define-fun let200!p () (Poly Int) (PMul let199!p let89!p))
(define-fun let87!p () (Poly Int) (PConst 8))
(define-fun let198!p () (Poly Int) (PMul let197!p let87!p))
(define-fun let85!p () (Poly Int) (PConst 16))
(define-fun let196!p () (Poly Int) (PMul let195!p let85!p))
(define-fun let83!p () (Poly Int) (PConst 32))
(define-fun let194!p () (Poly Int) (PMul let193!p let83!p))
(define-fun let81!p () (Poly Int) (PConst 64))
(define-fun let192!p () (Poly Int) (PMul let191!p let81!p))
(define-fun let79!p () (Poly Int) (PConst 128))
(define-fun let190!p () (Poly Int) (PMul let189!p let79!p))
(define-fun let77!p () (Poly Int) (PConst 256))
(define-fun let188!p () (Poly Int) (PMul let187!p let77!p))
(define-fun let75!p () (Poly Int) (PConst 512))
(define-fun let186!p () (Poly Int) (PMul let185!p let75!p))
(define-fun let109!p () (Poly Int) (PConst 1024))
(define-fun let184!p () (Poly Int) (PMul let183!p let109!p))
(define-fun let107!p () (Poly Int) (PConst 2048))
(define-fun let182!p () (Poly Int) (PMul let1!p let107!p))
(define-fun let204!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let203!p let202!p) let200!p) let198!p) let196!p) let194!p) let192!p) let190!p) let188!p) let186!p) let184!p) let182!p))
(define-fun let68!p () (Poly Int) (PConst a_def_1_bit0))
(define-fun let65!p () (Poly Int) (PConst a_def_1_bit1))
(define-fun let179!p () (Poly Int) (PMul let65!p let91!p))
(define-fun let62!p () (Poly Int) (PConst a_def_1_bit2))
(define-fun let178!p () (Poly Int) (PMul let62!p let89!p))
(define-fun let59!p () (Poly Int) (PConst a_def_1_bit3))
(define-fun let177!p () (Poly Int) (PMul let59!p let87!p))
(define-fun let56!p () (Poly Int) (PConst a_def_1_bit4))
(define-fun let176!p () (Poly Int) (PMul let56!p let85!p))
(define-fun let53!p () (Poly Int) (PConst a_def_1_bit5))
(define-fun let175!p () (Poly Int) (PMul let53!p let83!p))
(define-fun let50!p () (Poly Int) (PConst a_def_1_bit6))
(define-fun let174!p () (Poly Int) (PMul let50!p let81!p))
(define-fun let47!p () (Poly Int) (PConst a_def_1_bit7))
(define-fun let173!p () (Poly Int) (PMul let47!p let79!p))
(define-fun let44!p () (Poly Int) (PConst a_def_1_bit8))
(define-fun let172!p () (Poly Int) (PMul let44!p let77!p))
(define-fun let41!p () (Poly Int) (PConst a_def_1_bit9))
(define-fun let171!p () (Poly Int) (PMul let41!p let75!p))
(define-fun let38!p () (Poly Int) (PConst a_def_1_bit10))
(define-fun let73!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581183489))
(define-fun let170!p () (Poly Int) (PMul let38!p let73!p))
(define-fun let180!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let68!p let179!p) let178!p) let177!p) let176!p) let175!p) let174!p) let173!p) let172!p) let171!p) let170!p))
(define-fun let34!p () (Poly Int) (PConst b_def_1_bit0))
(define-fun let31!p () (Poly Int) (PConst b_def_1_bit1))
(define-fun let167!p () (Poly Int) (PMul let31!p let91!p))
(define-fun let28!p () (Poly Int) (PConst b_def_1_bit2))
(define-fun let166!p () (Poly Int) (PMul let28!p let89!p))
(define-fun let25!p () (Poly Int) (PConst b_def_1_bit3))
(define-fun let165!p () (Poly Int) (PMul let25!p let87!p))
(define-fun let22!p () (Poly Int) (PConst b_def_1_bit4))
(define-fun let164!p () (Poly Int) (PMul let22!p let85!p))
(define-fun let19!p () (Poly Int) (PConst b_def_1_bit5))
(define-fun let163!p () (Poly Int) (PMul let19!p let83!p))
(define-fun let16!p () (Poly Int) (PConst b_def_1_bit6))
(define-fun let162!p () (Poly Int) (PMul let16!p let81!p))
(define-fun let13!p () (Poly Int) (PConst b_def_1_bit7))
(define-fun let161!p () (Poly Int) (PMul let13!p let79!p))
(define-fun let10!p () (Poly Int) (PConst b_def_1_bit8))
(define-fun let160!p () (Poly Int) (PMul let10!p let77!p))
(define-fun let7!p () (Poly Int) (PConst b_def_1_bit9))
(define-fun let159!p () (Poly Int) (PMul let7!p let75!p))
(define-fun let4!p () (Poly Int) (PConst b_def_1_bit10))
(define-fun let158!p () (Poly Int) (PMul let4!p let73!p))
(define-fun let168!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let34!p let167!p) let166!p) let165!p) let164!p) let163!p) let162!p) let161!p) let160!p) let159!p) let158!p))
(define-fun let169!p () (Poly Int) (PNeg let168!p))
(define-fun let72!p () (Poly Int) (PConst 2047))
(define-fun let181!p () (Poly Int) (PAdd (PAdd let180!p let169!p) let72!p))
(define-fun let130!p () (Poly Int) (PConst fresh_pf12_cmp_bit0))
(define-fun let155!p () (Poly Int) (PMul let130!p let130!p))
(define-fun let128!p () (Poly Int) (PConst fresh_pf13_cmp_bit1))
(define-fun let153!p () (Poly Int) (PMul let128!p let128!p))
(define-fun let126!p () (Poly Int) (PConst fresh_pf14_cmp_bit2))
(define-fun let151!p () (Poly Int) (PMul let126!p let126!p))
(define-fun let124!p () (Poly Int) (PConst fresh_pf15_cmp_bit3))
(define-fun let149!p () (Poly Int) (PMul let124!p let124!p))
(define-fun let122!p () (Poly Int) (PConst fresh_pf16_cmp_bit4))
(define-fun let147!p () (Poly Int) (PMul let122!p let122!p))
(define-fun let120!p () (Poly Int) (PConst fresh_pf17_cmp_bit5))
(define-fun let145!p () (Poly Int) (PMul let120!p let120!p))
(define-fun let118!p () (Poly Int) (PConst fresh_pf18_cmp_bit6))
(define-fun let143!p () (Poly Int) (PMul let118!p let118!p))
(define-fun let116!p () (Poly Int) (PConst fresh_pf19_cmp_bit7))
(define-fun let141!p () (Poly Int) (PMul let116!p let116!p))
(define-fun let114!p () (Poly Int) (PConst fresh_pf20_cmp_bit8))
(define-fun let139!p () (Poly Int) (PMul let114!p let114!p))
(define-fun let112!p () (Poly Int) (PConst fresh_pf21_cmp_bit9))
(define-fun let137!p () (Poly Int) (PMul let112!p let112!p))
(define-fun let110!p () (Poly Int) (PConst fresh_pf22_cmp_bit10))
(define-fun let135!p () (Poly Int) (PMul let110!p let110!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf23_cmp_bit11))
(define-fun let133!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let129!p () (Poly Int) (PMul let128!p let91!p))
(define-fun let127!p () (Poly Int) (PMul let126!p let89!p))
(define-fun let125!p () (Poly Int) (PMul let124!p let87!p))
(define-fun let123!p () (Poly Int) (PMul let122!p let85!p))
(define-fun let121!p () (Poly Int) (PMul let120!p let83!p))
(define-fun let119!p () (Poly Int) (PMul let118!p let81!p))
(define-fun let117!p () (Poly Int) (PMul let116!p let79!p))
(define-fun let115!p () (Poly Int) (PMul let114!p let77!p))
(define-fun let113!p () (Poly Int) (PMul let112!p let75!p))
(define-fun let111!p () (Poly Int) (PMul let110!p let109!p))
(define-fun let108!p () (Poly Int) (PMul let0!p let107!p))
(define-fun let131!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let130!p let129!p) let127!p) let125!p) let123!p) let121!p) let119!p) let117!p) let115!p) let113!p) let111!p) let108!p))
(define-fun let67!p () (Poly Int) (PConst a_def_2_bit0))
(define-fun let64!p () (Poly Int) (PConst a_def_2_bit1))
(define-fun let104!p () (Poly Int) (PMul let64!p let91!p))
(define-fun let61!p () (Poly Int) (PConst a_def_2_bit2))
(define-fun let103!p () (Poly Int) (PMul let61!p let89!p))
(define-fun let58!p () (Poly Int) (PConst a_def_2_bit3))
(define-fun let102!p () (Poly Int) (PMul let58!p let87!p))
(define-fun let55!p () (Poly Int) (PConst a_def_2_bit4))
(define-fun let101!p () (Poly Int) (PMul let55!p let85!p))
(define-fun let52!p () (Poly Int) (PConst a_def_2_bit5))
(define-fun let100!p () (Poly Int) (PMul let52!p let83!p))
(define-fun let49!p () (Poly Int) (PConst a_def_2_bit6))
(define-fun let99!p () (Poly Int) (PMul let49!p let81!p))
(define-fun let46!p () (Poly Int) (PConst a_def_2_bit7))
(define-fun let98!p () (Poly Int) (PMul let46!p let79!p))
(define-fun let43!p () (Poly Int) (PConst a_def_2_bit8))
(define-fun let97!p () (Poly Int) (PMul let43!p let77!p))
(define-fun let40!p () (Poly Int) (PConst a_def_2_bit9))
(define-fun let96!p () (Poly Int) (PMul let40!p let75!p))
(define-fun let37!p () (Poly Int) (PConst a_def_2_bit10))
(define-fun let95!p () (Poly Int) (PMul let37!p let73!p))
(define-fun let105!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let67!p let104!p) let103!p) let102!p) let101!p) let100!p) let99!p) let98!p) let97!p) let96!p) let95!p))
(define-fun let33!p () (Poly Int) (PConst b_def_2_bit0))
(define-fun let30!p () (Poly Int) (PConst b_def_2_bit1))
(define-fun let92!p () (Poly Int) (PMul let30!p let91!p))
(define-fun let27!p () (Poly Int) (PConst b_def_2_bit2))
(define-fun let90!p () (Poly Int) (PMul let27!p let89!p))
(define-fun let24!p () (Poly Int) (PConst b_def_2_bit3))
(define-fun let88!p () (Poly Int) (PMul let24!p let87!p))
(define-fun let21!p () (Poly Int) (PConst b_def_2_bit4))
(define-fun let86!p () (Poly Int) (PMul let21!p let85!p))
(define-fun let18!p () (Poly Int) (PConst b_def_2_bit5))
(define-fun let84!p () (Poly Int) (PMul let18!p let83!p))
(define-fun let15!p () (Poly Int) (PConst b_def_2_bit6))
(define-fun let82!p () (Poly Int) (PMul let15!p let81!p))
(define-fun let12!p () (Poly Int) (PConst b_def_2_bit7))
(define-fun let80!p () (Poly Int) (PMul let12!p let79!p))
(define-fun let9!p () (Poly Int) (PConst b_def_2_bit8))
(define-fun let78!p () (Poly Int) (PMul let9!p let77!p))
(define-fun let6!p () (Poly Int) (PConst b_def_2_bit9))
(define-fun let76!p () (Poly Int) (PMul let6!p let75!p))
(define-fun let3!p () (Poly Int) (PConst b_def_2_bit10))
(define-fun let74!p () (Poly Int) (PMul let3!p let73!p))
(define-fun let93!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let33!p let92!p) let90!p) let88!p) let86!p) let84!p) let82!p) let80!p) let78!p) let76!p) let74!p))
(define-fun let94!p () (Poly Int) (PNeg let93!p))
(define-fun let106!p () (Poly Int) (PAdd (PAdd let105!p let94!p) let72!p))
; native part
(assert (>= fresh_pf23_cmp_bit11 0)) ; native 0
(assert (< fresh_pf23_cmp_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf11_cmp_bit11 0)) ; native 2
(assert (< fresh_pf11_cmp_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= b_def_2_bit10 0)) ; native 4
(assert (< b_def_2_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= b_def_1_bit10 0)) ; native 6
(assert (< b_def_1_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= b_def_2_bit9 0)) ; native 8
(assert (< b_def_2_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= b_def_1_bit9 0)) ; native 10
(assert (< b_def_1_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= b_def_2_bit8 0)) ; native 12
(assert (< b_def_2_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= b_def_1_bit8 0)) ; native 14
(assert (< b_def_1_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= b_def_2_bit7 0)) ; native 16
(assert (< b_def_2_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= b_def_1_bit7 0)) ; native 18
(assert (< b_def_1_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= b_def_2_bit6 0)) ; native 20
(assert (< b_def_2_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= b_def_1_bit6 0)) ; native 22
(assert (< b_def_1_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= b_def_2_bit5 0)) ; native 24
(assert (< b_def_2_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= b_def_1_bit5 0)) ; native 26
(assert (< b_def_1_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= b_def_2_bit4 0)) ; native 28
(assert (< b_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= b_def_1_bit4 0)) ; native 30
(assert (< b_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= b_def_2_bit3 0)) ; native 32
(assert (< b_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= b_def_1_bit3 0)) ; native 34
(assert (< b_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= b_def_2_bit2 0)) ; native 36
(assert (< b_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= b_def_1_bit2 0)) ; native 38
(assert (< b_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= b_def_2_bit1 0)) ; native 40
(assert (< b_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= b_def_1_bit1 0)) ; native 42
(assert (< b_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= b_def_2_bit0 0)) ; native 44
(assert (< b_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= b_def_1_bit0 0)) ; native 46
(assert (< b_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= a_def_2_bit10 0)) ; native 48
(assert (< a_def_2_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= a_def_1_bit10 0)) ; native 50
(assert (< a_def_1_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= a_def_2_bit9 0)) ; native 52
(assert (< a_def_2_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= a_def_1_bit9 0)) ; native 54
(assert (< a_def_1_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= a_def_2_bit8 0)) ; native 56
(assert (< a_def_2_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= a_def_1_bit8 0)) ; native 58
(assert (< a_def_1_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= a_def_2_bit7 0)) ; native 60
(assert (< a_def_2_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= a_def_1_bit7 0)) ; native 62
(assert (< a_def_1_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= a_def_2_bit6 0)) ; native 64
(assert (< a_def_2_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= a_def_1_bit6 0)) ; native 66
(assert (< a_def_1_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= a_def_2_bit5 0)) ; native 68
(assert (< a_def_2_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= a_def_1_bit5 0)) ; native 70
(assert (< a_def_1_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= a_def_2_bit4 0)) ; native 72
(assert (< a_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= a_def_1_bit4 0)) ; native 74
(assert (< a_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert (>= a_def_2_bit3 0)) ; native 76
(assert (< a_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 77
(assert (>= a_def_1_bit3 0)) ; native 78
(assert (< a_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 79
(assert (>= a_def_2_bit2 0)) ; native 80
(assert (< a_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 81
(assert (>= a_def_1_bit2 0)) ; native 82
(assert (< a_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 83
(assert (>= a_def_2_bit1 0)) ; native 84
(assert (< a_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 85
(assert (>= a_def_1_bit1 0)) ; native 86
(assert (< a_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 87
(assert (>= a_def_2_bit0 0)) ; native 88
(assert (< a_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 89
(assert (>= a_def_1_bit0 0)) ; native 90
(assert (< a_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 91
(assert (>= fresh_pf22_cmp_bit10 0)) ; native 92
(assert (< fresh_pf22_cmp_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 93
(assert (>= fresh_pf21_cmp_bit9 0)) ; native 94
(assert (< fresh_pf21_cmp_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 95
(assert (>= fresh_pf20_cmp_bit8 0)) ; native 96
(assert (< fresh_pf20_cmp_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 97
(assert (>= fresh_pf19_cmp_bit7 0)) ; native 98
(assert (< fresh_pf19_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 99
(assert (>= fresh_pf18_cmp_bit6 0)) ; native 100
(assert (< fresh_pf18_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 101
(assert (>= fresh_pf17_cmp_bit5 0)) ; native 102
(assert (< fresh_pf17_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 103
(assert (>= fresh_pf16_cmp_bit4 0)) ; native 104
(assert (< fresh_pf16_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 105
(assert (>= fresh_pf15_cmp_bit3 0)) ; native 106
(assert (< fresh_pf15_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 107
(assert (>= fresh_pf14_cmp_bit2 0)) ; native 108
(assert (< fresh_pf14_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 109
(assert (>= fresh_pf13_cmp_bit1 0)) ; native 110
(assert (< fresh_pf13_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 111
(assert (>= fresh_pf12_cmp_bit0 0)) ; native 112
(assert (< fresh_pf12_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 113
(assert (>= fresh_pf10_cmp_bit10 0)) ; native 114
(assert (< fresh_pf10_cmp_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 115
(assert (>= fresh_pf9_cmp_bit9 0)) ; native 116
(assert (< fresh_pf9_cmp_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 117
(assert (>= fresh_pf8_cmp_bit8 0)) ; native 118
(assert (< fresh_pf8_cmp_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 119
(assert (>= fresh_pf7_cmp_bit7 0)) ; native 120
(assert (< fresh_pf7_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 121
(assert (>= fresh_pf6_cmp_bit6 0)) ; native 122
(assert (< fresh_pf6_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 123
(assert (>= fresh_pf5_cmp_bit5 0)) ; native 124
(assert (< fresh_pf5_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 125
(assert (>= fresh_pf4_cmp_bit4 0)) ; native 126
(assert (< fresh_pf4_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 127
(assert (>= fresh_pf3_cmp_bit3 0)) ; native 128
(assert (< fresh_pf3_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 129
(assert (>= fresh_pf2_cmp_bit2 0)) ; native 130
(assert (< fresh_pf2_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 131
(assert (>= fresh_pf1_cmp_bit1 0)) ; native 132
(assert (< fresh_pf1_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 133
(assert (>= fresh_pf0_cmp_bit0 0)) ; native 134
(assert (< fresh_pf0_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 135
(assert let229) ; native 136
(assert let227) ; native 137
(assert let225) ; native 138
(assert let223) ; native 139
(assert let221) ; native 140
(assert let219) ; native 141
(assert let217) ; native 142
(assert let215) ; native 143
(assert let213) ; native 144
(assert let211) ; native 145
(assert let209) ; native 146
(assert let207) ; native 147
(assert let205) ; native 148
(assert let156) ; native 149
(assert let154) ; native 150
(assert let152) ; native 151
(assert let150) ; native 152
(assert let148) ; native 153
(assert let146) ; native 154
(assert let144) ; native 155
(assert let142) ; native 156
(assert let140) ; native 157
(assert let138) ; native 158
(assert let136) ; native 159
(assert let134) ; native 160
(assert let132) ; native 161
(assert let69) ; native 162
(assert let66) ; native 163
(assert let63) ; native 164
(assert let60) ; native 165
(assert let57) ; native 166
(assert let54) ; native 167
(assert let51) ; native 168
(assert let48) ; native 169
(assert let45) ; native 170
(assert let42) ; native 171
(assert let39) ; native 172
(assert let35) ; native 173
(assert let32) ; native 174
(assert let29) ; native 175
(assert let26) ; native 176
(assert let23) ; native 177
(assert let20) ; native 178
(assert let17) ; native 179
(assert let14) ; native 180
(assert let11) ; native 181
(assert let8) ; native 182
(assert let5) ; native 183
(assert (not let2)) ; native 184
; algebraic part
(assert (eqmodP1 let228!p let203!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 136
(assert (eqmodP1 let226!p let201!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 137
(assert (eqmodP1 let224!p let199!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 138
(assert (eqmodP1 let222!p let197!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 139
(assert (eqmodP1 let220!p let195!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 140
(assert (eqmodP1 let218!p let193!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 141
(assert (eqmodP1 let216!p let191!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 142
(assert (eqmodP1 let214!p let189!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 143
(assert (eqmodP1 let212!p let187!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 144
(assert (eqmodP1 let210!p let185!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 145
(assert (eqmodP1 let208!p let183!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 146
(assert (eqmodP1 let206!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 147
(assert (eqmodP1 let204!p let181!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 148
(assert (eqmodP1 let155!p let130!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 149
(assert (eqmodP1 let153!p let128!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 150
(assert (eqmodP1 let151!p let126!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 151
(assert (eqmodP1 let149!p let124!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 152
(assert (eqmodP1 let147!p let122!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 153
(assert (eqmodP1 let145!p let120!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 154
(assert (eqmodP1 let143!p let118!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 155
(assert (eqmodP1 let141!p let116!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 156
(assert (eqmodP1 let139!p let114!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 157
(assert (eqmodP1 let137!p let112!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 158
(assert (eqmodP1 let135!p let110!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 159
(assert (eqmodP1 let133!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 160
(assert (eqmodP1 let131!p let106!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 161
(assert (eqmodP1 let68!p let67!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 162
(assert (eqmodP1 let65!p let64!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 163
(assert (eqmodP1 let62!p let61!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 164
(assert (eqmodP1 let59!p let58!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 165
(assert (eqmodP1 let56!p let55!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 166
(assert (eqmodP1 let53!p let52!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 167
(assert (eqmodP1 let50!p let49!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 168
(assert (eqmodP1 let47!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 169
(assert (eqmodP1 let44!p let43!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 170
(assert (eqmodP1 let41!p let40!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 171
(assert (eqmodP1 let38!p let37!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 172
(assert (eqmodP1 let34!p let33!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 173
(assert (eqmodP1 let31!p let30!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 174
(assert (eqmodP1 let28!p let27!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 175
(assert (eqmodP1 let25!p let24!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 176
(assert (eqmodP1 let22!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 177
(assert (eqmodP1 let19!p let18!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 178
(assert (eqmodP1 let16!p let15!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 179
(assert (eqmodP1 let13!p let12!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 180
(assert (eqmodP1 let10!p let9!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 181
(assert (eqmodP1 let7!p let6!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 182
(assert (eqmodP1 let4!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 183
(assert (not (eqmodP1 let1!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 184
(check-sat)
(exit)
