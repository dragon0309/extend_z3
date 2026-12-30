; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvshl_8.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 45/45/45/45 disj 0/0/0/0 neg 1/1/1/1 other 104/0/104/0; selectors 0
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
(declare-fun fresh_pf26_shift_bit7 () Int)
(declare-fun fresh_pf25_shift_bit6 () Int)
(declare-fun fresh_pf24_shift_bit5 () Int)
(declare-fun fresh_pf23_shift_bit4 () Int)
(declare-fun fresh_pf22_shift_bit3 () Int)
(declare-fun fresh_pf21_shift_bit2 () Int)
(declare-fun fresh_pf20_shift_bit1 () Int)
(declare-fun fresh_pf19_shift_bit0 () Int)
(declare-fun fresh_pf9_shift_bit7 () Int)
(declare-fun fresh_pf8_shift_bit6 () Int)
(declare-fun fresh_pf7_shift_bit5 () Int)
(declare-fun fresh_pf6_shift_bit4 () Int)
(declare-fun fresh_pf5_shift_bit3 () Int)
(declare-fun fresh_pf4_shift_bit2 () Int)
(declare-fun fresh_pf3_shift_bit1 () Int)
(declare-fun fresh_pf2_shift_bit0 () Int)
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
(declare-fun a_def_2_uint () Int)
(declare-fun a_def_1_uint () Int)
(declare-fun fresh_pf18_is_zero () Int)
(declare-fun fresh_pf33_shift_bit14 () Int)
(declare-fun fresh_pf32_shift_bit13 () Int)
(declare-fun fresh_pf31_shift_bit12 () Int)
(declare-fun fresh_pf30_shift_bit11 () Int)
(declare-fun fresh_pf29_shift_bit10 () Int)
(declare-fun fresh_pf28_shift_bit9 () Int)
(declare-fun fresh_pf27_shift_bit8 () Int)
(declare-fun fresh_pf17_is_zero_inv () Int)
(declare-fun fresh_pf1_is_zero () Int)
(declare-fun fresh_pf16_shift_bit14 () Int)
(declare-fun fresh_pf15_shift_bit13 () Int)
(declare-fun fresh_pf14_shift_bit12 () Int)
(declare-fun fresh_pf13_shift_bit11 () Int)
(declare-fun fresh_pf12_shift_bit10 () Int)
(declare-fun fresh_pf11_shift_bit9 () Int)
(declare-fun fresh_pf10_shift_bit8 () Int)
(declare-fun fresh_pf0_is_zero_inv () Int)
(define-fun let0 () Int 128)
(define-fun let1 () Int fresh_pf26_shift_bit7)
(define-fun let2 () Int (* let1 let0))
(define-fun let3 () Int 64)
(define-fun let4 () Int fresh_pf25_shift_bit6)
(define-fun let5 () Int (* let4 let3))
(define-fun let6 () Int 32)
(define-fun let7 () Int fresh_pf24_shift_bit5)
(define-fun let8 () Int (* let7 let6))
(define-fun let9 () Int 16)
(define-fun let10 () Int fresh_pf23_shift_bit4)
(define-fun let11 () Int (* let10 let9))
(define-fun let12 () Int 8)
(define-fun let13 () Int fresh_pf22_shift_bit3)
(define-fun let14 () Int (* let13 let12))
(define-fun let15 () Int 4)
(define-fun let16 () Int fresh_pf21_shift_bit2)
(define-fun let17 () Int (* let16 let15))
(define-fun let18 () Int 2)
(define-fun let19 () Int fresh_pf20_shift_bit1)
(define-fun let20 () Int (* let19 let18))
(define-fun let21 () Int fresh_pf19_shift_bit0)
(define-fun let22 () Int (+ let21 let20 let17 let14 let11 let8 let5 let2))
(define-fun let23 () Int fresh_pf9_shift_bit7)
(define-fun let24 () Int (* let23 let0))
(define-fun let25 () Int fresh_pf8_shift_bit6)
(define-fun let26 () Int (* let25 let3))
(define-fun let27 () Int fresh_pf7_shift_bit5)
(define-fun let28 () Int (* let27 let6))
(define-fun let29 () Int fresh_pf6_shift_bit4)
(define-fun let30 () Int (* let29 let9))
(define-fun let31 () Int fresh_pf5_shift_bit3)
(define-fun let32 () Int (* let31 let12))
(define-fun let33 () Int fresh_pf4_shift_bit2)
(define-fun let34 () Int (* let33 let15))
(define-fun let35 () Int fresh_pf3_shift_bit1)
(define-fun let36 () Int (* let35 let18))
(define-fun let37 () Int fresh_pf2_shift_bit0)
(define-fun let38 () Int (+ let37 let36 let34 let32 let30 let28 let26 let24))
(define-fun let39 () Bool (= (mod (- let38 let22) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let40 () Int b_def_2_bit7)
(define-fun let41 () Int b_def_1_bit7)
(define-fun let42 () Bool (= (mod (- let41 let40) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let43 () Int b_def_2_bit6)
(define-fun let44 () Int b_def_1_bit6)
(define-fun let45 () Bool (= (mod (- let44 let43) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Int b_def_2_bit5)
(define-fun let47 () Int b_def_1_bit5)
(define-fun let48 () Bool (= (mod (- let47 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let49 () Int b_def_2_bit4)
(define-fun let50 () Int b_def_1_bit4)
(define-fun let51 () Bool (= (mod (- let50 let49) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let52 () Int b_def_2_bit3)
(define-fun let53 () Int b_def_1_bit3)
(define-fun let54 () Bool (= (mod (- let53 let52) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let55 () Int b_def_2_bit2)
(define-fun let56 () Int b_def_1_bit2)
(define-fun let57 () Bool (= (mod (- let56 let55) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let58 () Int b_def_2_bit1)
(define-fun let59 () Int b_def_1_bit1)
(define-fun let60 () Bool (= (mod (- let59 let58) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let61 () Int b_def_2_bit0)
(define-fun let62 () Int b_def_1_bit0)
(define-fun let63 () Bool (= (mod (- let62 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let64 () Bool (and let63 let60 let57 let54 let51 let48 let45 let42))
(define-fun let65 () Int a_def_2_uint)
(define-fun let66 () Int a_def_1_uint)
(define-fun let67 () Bool (= (mod (- let66 let65) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let68 () Bool (and let67 let64))
(define-fun let69 () Int (- let65))
(define-fun let70 () Int (* let65 let18))
(define-fun let71 () Int (+ let70 let69))
(define-fun let72 () Int (* let61 let71))
(define-fun let73 () Int (+ let72 let65))
(define-fun let74 () Int (- let73))
(define-fun let75 () Int (* let73 let15))
(define-fun let76 () Int (+ let75 let74))
(define-fun let77 () Int (* let58 let76))
(define-fun let78 () Int (+ let77 let73))
(define-fun let79 () Int (- let78))
(define-fun let80 () Int (* let78 let9))
(define-fun let81 () Int (+ let80 let79))
(define-fun let82 () Int (* let55 let81))
(define-fun let83 () Int (+ let82 let78))
(define-fun let84 () Int (- let83))
(define-fun let85 () Int 1)
(define-fun let86 () Int fresh_pf18_is_zero)
(define-fun let87 () Int (- let86))
(define-fun let88 () Int (+ let87 let85))
(define-fun let89 () Int (* let88 let84))
(define-fun let90 () Int (+ let89 let83))
(define-fun let91 () Int 16384)
(define-fun let92 () Int fresh_pf33_shift_bit14)
(define-fun let93 () Int (* let92 let91))
(define-fun let94 () Int 8192)
(define-fun let95 () Int fresh_pf32_shift_bit13)
(define-fun let96 () Int (* let95 let94))
(define-fun let97 () Int 4096)
(define-fun let98 () Int fresh_pf31_shift_bit12)
(define-fun let99 () Int (* let98 let97))
(define-fun let100 () Int 2048)
(define-fun let101 () Int fresh_pf30_shift_bit11)
(define-fun let102 () Int (* let101 let100))
(define-fun let103 () Int 1024)
(define-fun let104 () Int fresh_pf29_shift_bit10)
(define-fun let105 () Int (* let104 let103))
(define-fun let106 () Int 512)
(define-fun let107 () Int fresh_pf28_shift_bit9)
(define-fun let108 () Int (* let107 let106))
(define-fun let109 () Int 256)
(define-fun let110 () Int fresh_pf27_shift_bit8)
(define-fun let111 () Int (* let110 let109))
(define-fun let112 () Int (+ let21 let20 let17 let14 let11 let8 let5 let2 let111 let108 let105 let102 let99 let96 let93))
(define-fun let113 () Bool (= (mod (- let112 let90) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let114 () Int (* let92 let92))
(define-fun let115 () Bool (= (mod (- let114 let92) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let116 () Int (* let95 let95))
(define-fun let117 () Bool (= (mod (- let116 let95) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let118 () Int (* let98 let98))
(define-fun let119 () Bool (= (mod (- let118 let98) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let120 () Int (* let101 let101))
(define-fun let121 () Bool (= (mod (- let120 let101) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let122 () Int (* let104 let104))
(define-fun let123 () Bool (= (mod (- let122 let104) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let124 () Int (* let107 let107))
(define-fun let125 () Bool (= (mod (- let124 let107) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let126 () Int (* let110 let110))
(define-fun let127 () Bool (= (mod (- let126 let110) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let128 () Int (* let1 let1))
(define-fun let129 () Bool (= (mod (- let128 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let130 () Int (* let4 let4))
(define-fun let131 () Bool (= (mod (- let130 let4) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let132 () Int (* let7 let7))
(define-fun let133 () Bool (= (mod (- let132 let7) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let134 () Int (* let10 let10))
(define-fun let135 () Bool (= (mod (- let134 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let136 () Int (* let13 let13))
(define-fun let137 () Bool (= (mod (- let136 let13) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let138 () Int (* let16 let16))
(define-fun let139 () Bool (= (mod (- let138 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let140 () Int (* let19 let19))
(define-fun let141 () Bool (= (mod (- let140 let19) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let142 () Int (* let21 let21))
(define-fun let143 () Bool (= (mod (- let142 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let144 () Int 0)
(define-fun let145 () Int (+ let52 let49 let46 let43 let40))
(define-fun let146 () Int (* let86 let145))
(define-fun let147 () Bool (= (mod (- let146 let144) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let148 () Int fresh_pf17_is_zero_inv)
(define-fun let149 () Int (* let148 let145))
(define-fun let150 () Bool (= (mod (- let149 let88) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let151 () Bool (and let150 let147 let143 let141 let139 let137 let135 let133 let131 let129 let127 let125 let123 let121 let119 let117 let115 let113))
(define-fun let152 () Int (- let66))
(define-fun let153 () Int (* let66 let18))
(define-fun let154 () Int (+ let153 let152))
(define-fun let155 () Int (* let62 let154))
(define-fun let156 () Int (+ let155 let66))
(define-fun let157 () Int (- let156))
(define-fun let158 () Int (* let156 let15))
(define-fun let159 () Int (+ let158 let157))
(define-fun let160 () Int (* let59 let159))
(define-fun let161 () Int (+ let160 let156))
(define-fun let162 () Int (- let161))
(define-fun let163 () Int (* let161 let9))
(define-fun let164 () Int (+ let163 let162))
(define-fun let165 () Int (* let56 let164))
(define-fun let166 () Int (+ let165 let161))
(define-fun let167 () Int (- let166))
(define-fun let168 () Int fresh_pf1_is_zero)
(define-fun let169 () Int (- let168))
(define-fun let170 () Int (+ let169 let85))
(define-fun let171 () Int (* let170 let167))
(define-fun let172 () Int (+ let171 let166))
(define-fun let173 () Int fresh_pf16_shift_bit14)
(define-fun let174 () Int (* let173 let91))
(define-fun let175 () Int fresh_pf15_shift_bit13)
(define-fun let176 () Int (* let175 let94))
(define-fun let177 () Int fresh_pf14_shift_bit12)
(define-fun let178 () Int (* let177 let97))
(define-fun let179 () Int fresh_pf13_shift_bit11)
(define-fun let180 () Int (* let179 let100))
(define-fun let181 () Int fresh_pf12_shift_bit10)
(define-fun let182 () Int (* let181 let103))
(define-fun let183 () Int fresh_pf11_shift_bit9)
(define-fun let184 () Int (* let183 let106))
(define-fun let185 () Int fresh_pf10_shift_bit8)
(define-fun let186 () Int (* let185 let109))
(define-fun let187 () Int (+ let37 let36 let34 let32 let30 let28 let26 let24 let186 let184 let182 let180 let178 let176 let174))
(define-fun let188 () Bool (= (mod (- let187 let172) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let189 () Int (* let173 let173))
(define-fun let190 () Bool (= (mod (- let189 let173) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let191 () Int (* let175 let175))
(define-fun let192 () Bool (= (mod (- let191 let175) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let193 () Int (* let177 let177))
(define-fun let194 () Bool (= (mod (- let193 let177) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let195 () Int (* let179 let179))
(define-fun let196 () Bool (= (mod (- let195 let179) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let197 () Int (* let181 let181))
(define-fun let198 () Bool (= (mod (- let197 let181) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let199 () Int (* let183 let183))
(define-fun let200 () Bool (= (mod (- let199 let183) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let201 () Int (* let185 let185))
(define-fun let202 () Bool (= (mod (- let201 let185) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let203 () Int (* let23 let23))
(define-fun let204 () Bool (= (mod (- let203 let23) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let205 () Int (* let25 let25))
(define-fun let206 () Bool (= (mod (- let205 let25) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let207 () Int (* let27 let27))
(define-fun let208 () Bool (= (mod (- let207 let27) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let209 () Int (* let29 let29))
(define-fun let210 () Bool (= (mod (- let209 let29) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let211 () Int (* let31 let31))
(define-fun let212 () Bool (= (mod (- let211 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let213 () Int (* let33 let33))
(define-fun let214 () Bool (= (mod (- let213 let33) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let215 () Int (* let35 let35))
(define-fun let216 () Bool (= (mod (- let215 let35) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let217 () Int (* let37 let37))
(define-fun let218 () Bool (= (mod (- let217 let37) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let219 () Int (+ let53 let50 let47 let44 let41))
(define-fun let220 () Int (* let168 let219))
(define-fun let221 () Bool (= (mod (- let220 let144) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let222 () Int fresh_pf0_is_zero_inv)
(define-fun let223 () Int (* let222 let219))
(define-fun let224 () Bool (= (mod (- let223 let170) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let225 () Bool (and let224 let221 let218 let216 let214 let212 let210 let208 let206 let204 let202 let200 let198 let196 let194 let192 let190 let188))
(define-fun let226 () Bool (and let225 let151 let68))
(define-fun let227 () Bool (=> let226 let39))
(define-fun let228 () Bool (not let227))
(define-fun let222!p () (Poly Int) (PConst fresh_pf0_is_zero_inv))
(define-fun let53!p () (Poly Int) (PConst b_def_1_bit3))
(define-fun let50!p () (Poly Int) (PConst b_def_1_bit4))
(define-fun let47!p () (Poly Int) (PConst b_def_1_bit5))
(define-fun let44!p () (Poly Int) (PConst b_def_1_bit6))
(define-fun let41!p () (Poly Int) (PConst b_def_1_bit7))
(define-fun let219!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let53!p let50!p) let47!p) let44!p) let41!p))
(define-fun let223!p () (Poly Int) (PMul let222!p let219!p))
(define-fun let168!p () (Poly Int) (PConst fresh_pf1_is_zero))
(define-fun let169!p () (Poly Int) (PNeg let168!p))
(define-fun let85!p () (Poly Int) (PConst 1))
(define-fun let170!p () (Poly Int) (PAdd let169!p let85!p))
(define-fun let220!p () (Poly Int) (PMul let168!p let219!p))
(define-fun let144!p () (Poly Int) (PConst 0))
(define-fun let37!p () (Poly Int) (PConst fresh_pf2_shift_bit0))
(define-fun let217!p () (Poly Int) (PMul let37!p let37!p))
(define-fun let35!p () (Poly Int) (PConst fresh_pf3_shift_bit1))
(define-fun let215!p () (Poly Int) (PMul let35!p let35!p))
(define-fun let33!p () (Poly Int) (PConst fresh_pf4_shift_bit2))
(define-fun let213!p () (Poly Int) (PMul let33!p let33!p))
(define-fun let31!p () (Poly Int) (PConst fresh_pf5_shift_bit3))
(define-fun let211!p () (Poly Int) (PMul let31!p let31!p))
(define-fun let29!p () (Poly Int) (PConst fresh_pf6_shift_bit4))
(define-fun let209!p () (Poly Int) (PMul let29!p let29!p))
(define-fun let27!p () (Poly Int) (PConst fresh_pf7_shift_bit5))
(define-fun let207!p () (Poly Int) (PMul let27!p let27!p))
(define-fun let25!p () (Poly Int) (PConst fresh_pf8_shift_bit6))
(define-fun let205!p () (Poly Int) (PMul let25!p let25!p))
(define-fun let23!p () (Poly Int) (PConst fresh_pf9_shift_bit7))
(define-fun let203!p () (Poly Int) (PMul let23!p let23!p))
(define-fun let185!p () (Poly Int) (PConst fresh_pf10_shift_bit8))
(define-fun let201!p () (Poly Int) (PMul let185!p let185!p))
(define-fun let183!p () (Poly Int) (PConst fresh_pf11_shift_bit9))
(define-fun let199!p () (Poly Int) (PMul let183!p let183!p))
(define-fun let181!p () (Poly Int) (PConst fresh_pf12_shift_bit10))
(define-fun let197!p () (Poly Int) (PMul let181!p let181!p))
(define-fun let179!p () (Poly Int) (PConst fresh_pf13_shift_bit11))
(define-fun let195!p () (Poly Int) (PMul let179!p let179!p))
(define-fun let177!p () (Poly Int) (PConst fresh_pf14_shift_bit12))
(define-fun let193!p () (Poly Int) (PMul let177!p let177!p))
(define-fun let175!p () (Poly Int) (PConst fresh_pf15_shift_bit13))
(define-fun let191!p () (Poly Int) (PMul let175!p let175!p))
(define-fun let173!p () (Poly Int) (PConst fresh_pf16_shift_bit14))
(define-fun let189!p () (Poly Int) (PMul let173!p let173!p))
(define-fun let18!p () (Poly Int) (PConst 2))
(define-fun let36!p () (Poly Int) (PMul let35!p let18!p))
(define-fun let15!p () (Poly Int) (PConst 4))
(define-fun let34!p () (Poly Int) (PMul let33!p let15!p))
(define-fun let12!p () (Poly Int) (PConst 8))
(define-fun let32!p () (Poly Int) (PMul let31!p let12!p))
(define-fun let9!p () (Poly Int) (PConst 16))
(define-fun let30!p () (Poly Int) (PMul let29!p let9!p))
(define-fun let6!p () (Poly Int) (PConst 32))
(define-fun let28!p () (Poly Int) (PMul let27!p let6!p))
(define-fun let3!p () (Poly Int) (PConst 64))
(define-fun let26!p () (Poly Int) (PMul let25!p let3!p))
(define-fun let0!p () (Poly Int) (PConst 128))
(define-fun let24!p () (Poly Int) (PMul let23!p let0!p))
(define-fun let109!p () (Poly Int) (PConst 256))
(define-fun let186!p () (Poly Int) (PMul let185!p let109!p))
(define-fun let106!p () (Poly Int) (PConst 512))
(define-fun let184!p () (Poly Int) (PMul let183!p let106!p))
(define-fun let103!p () (Poly Int) (PConst 1024))
(define-fun let182!p () (Poly Int) (PMul let181!p let103!p))
(define-fun let100!p () (Poly Int) (PConst 2048))
(define-fun let180!p () (Poly Int) (PMul let179!p let100!p))
(define-fun let97!p () (Poly Int) (PConst 4096))
(define-fun let178!p () (Poly Int) (PMul let177!p let97!p))
(define-fun let94!p () (Poly Int) (PConst 8192))
(define-fun let176!p () (Poly Int) (PMul let175!p let94!p))
(define-fun let91!p () (Poly Int) (PConst 16384))
(define-fun let174!p () (Poly Int) (PMul let173!p let91!p))
(define-fun let187!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let37!p let36!p) let34!p) let32!p) let30!p) let28!p) let26!p) let24!p) let186!p) let184!p) let182!p) let180!p) let178!p) let176!p) let174!p))
(define-fun let56!p () (Poly Int) (PConst b_def_1_bit2))
(define-fun let59!p () (Poly Int) (PConst b_def_1_bit1))
(define-fun let62!p () (Poly Int) (PConst b_def_1_bit0))
(define-fun let66!p () (Poly Int) (PConst a_def_1_uint))
(define-fun let153!p () (Poly Int) (PMul let66!p let18!p))
(define-fun let152!p () (Poly Int) (PNeg let66!p))
(define-fun let154!p () (Poly Int) (PAdd let153!p let152!p))
(define-fun let155!p () (Poly Int) (PMul let62!p let154!p))
(define-fun let156!p () (Poly Int) (PAdd let155!p let66!p))
(define-fun let158!p () (Poly Int) (PMul let156!p let15!p))
(define-fun let157!p () (Poly Int) (PNeg let156!p))
(define-fun let159!p () (Poly Int) (PAdd let158!p let157!p))
(define-fun let160!p () (Poly Int) (PMul let59!p let159!p))
(define-fun let161!p () (Poly Int) (PAdd let160!p let156!p))
(define-fun let163!p () (Poly Int) (PMul let161!p let9!p))
(define-fun let162!p () (Poly Int) (PNeg let161!p))
(define-fun let164!p () (Poly Int) (PAdd let163!p let162!p))
(define-fun let165!p () (Poly Int) (PMul let56!p let164!p))
(define-fun let166!p () (Poly Int) (PAdd let165!p let161!p))
(define-fun let167!p () (Poly Int) (PNeg let166!p))
(define-fun let171!p () (Poly Int) (PMul let170!p let167!p))
(define-fun let172!p () (Poly Int) (PAdd let171!p let166!p))
(define-fun let148!p () (Poly Int) (PConst fresh_pf17_is_zero_inv))
(define-fun let52!p () (Poly Int) (PConst b_def_2_bit3))
(define-fun let49!p () (Poly Int) (PConst b_def_2_bit4))
(define-fun let46!p () (Poly Int) (PConst b_def_2_bit5))
(define-fun let43!p () (Poly Int) (PConst b_def_2_bit6))
(define-fun let40!p () (Poly Int) (PConst b_def_2_bit7))
(define-fun let145!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let52!p let49!p) let46!p) let43!p) let40!p))
(define-fun let149!p () (Poly Int) (PMul let148!p let145!p))
(define-fun let86!p () (Poly Int) (PConst fresh_pf18_is_zero))
(define-fun let87!p () (Poly Int) (PNeg let86!p))
(define-fun let88!p () (Poly Int) (PAdd let87!p let85!p))
(define-fun let146!p () (Poly Int) (PMul let86!p let145!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf19_shift_bit0))
(define-fun let142!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let19!p () (Poly Int) (PConst fresh_pf20_shift_bit1))
(define-fun let140!p () (Poly Int) (PMul let19!p let19!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf21_shift_bit2))
(define-fun let138!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let13!p () (Poly Int) (PConst fresh_pf22_shift_bit3))
(define-fun let136!p () (Poly Int) (PMul let13!p let13!p))
(define-fun let10!p () (Poly Int) (PConst fresh_pf23_shift_bit4))
(define-fun let134!p () (Poly Int) (PMul let10!p let10!p))
(define-fun let7!p () (Poly Int) (PConst fresh_pf24_shift_bit5))
(define-fun let132!p () (Poly Int) (PMul let7!p let7!p))
(define-fun let4!p () (Poly Int) (PConst fresh_pf25_shift_bit6))
(define-fun let130!p () (Poly Int) (PMul let4!p let4!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf26_shift_bit7))
(define-fun let128!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let110!p () (Poly Int) (PConst fresh_pf27_shift_bit8))
(define-fun let126!p () (Poly Int) (PMul let110!p let110!p))
(define-fun let107!p () (Poly Int) (PConst fresh_pf28_shift_bit9))
(define-fun let124!p () (Poly Int) (PMul let107!p let107!p))
(define-fun let104!p () (Poly Int) (PConst fresh_pf29_shift_bit10))
(define-fun let122!p () (Poly Int) (PMul let104!p let104!p))
(define-fun let101!p () (Poly Int) (PConst fresh_pf30_shift_bit11))
(define-fun let120!p () (Poly Int) (PMul let101!p let101!p))
(define-fun let98!p () (Poly Int) (PConst fresh_pf31_shift_bit12))
(define-fun let118!p () (Poly Int) (PMul let98!p let98!p))
(define-fun let95!p () (Poly Int) (PConst fresh_pf32_shift_bit13))
(define-fun let116!p () (Poly Int) (PMul let95!p let95!p))
(define-fun let92!p () (Poly Int) (PConst fresh_pf33_shift_bit14))
(define-fun let114!p () (Poly Int) (PMul let92!p let92!p))
(define-fun let20!p () (Poly Int) (PMul let19!p let18!p))
(define-fun let17!p () (Poly Int) (PMul let16!p let15!p))
(define-fun let14!p () (Poly Int) (PMul let13!p let12!p))
(define-fun let11!p () (Poly Int) (PMul let10!p let9!p))
(define-fun let8!p () (Poly Int) (PMul let7!p let6!p))
(define-fun let5!p () (Poly Int) (PMul let4!p let3!p))
(define-fun let2!p () (Poly Int) (PMul let1!p let0!p))
(define-fun let111!p () (Poly Int) (PMul let110!p let109!p))
(define-fun let108!p () (Poly Int) (PMul let107!p let106!p))
(define-fun let105!p () (Poly Int) (PMul let104!p let103!p))
(define-fun let102!p () (Poly Int) (PMul let101!p let100!p))
(define-fun let99!p () (Poly Int) (PMul let98!p let97!p))
(define-fun let96!p () (Poly Int) (PMul let95!p let94!p))
(define-fun let93!p () (Poly Int) (PMul let92!p let91!p))
(define-fun let112!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let21!p let20!p) let17!p) let14!p) let11!p) let8!p) let5!p) let2!p) let111!p) let108!p) let105!p) let102!p) let99!p) let96!p) let93!p))
(define-fun let55!p () (Poly Int) (PConst b_def_2_bit2))
(define-fun let58!p () (Poly Int) (PConst b_def_2_bit1))
(define-fun let61!p () (Poly Int) (PConst b_def_2_bit0))
(define-fun let65!p () (Poly Int) (PConst a_def_2_uint))
(define-fun let70!p () (Poly Int) (PMul let65!p let18!p))
(define-fun let69!p () (Poly Int) (PNeg let65!p))
(define-fun let71!p () (Poly Int) (PAdd let70!p let69!p))
(define-fun let72!p () (Poly Int) (PMul let61!p let71!p))
(define-fun let73!p () (Poly Int) (PAdd let72!p let65!p))
(define-fun let75!p () (Poly Int) (PMul let73!p let15!p))
(define-fun let74!p () (Poly Int) (PNeg let73!p))
(define-fun let76!p () (Poly Int) (PAdd let75!p let74!p))
(define-fun let77!p () (Poly Int) (PMul let58!p let76!p))
(define-fun let78!p () (Poly Int) (PAdd let77!p let73!p))
(define-fun let80!p () (Poly Int) (PMul let78!p let9!p))
(define-fun let79!p () (Poly Int) (PNeg let78!p))
(define-fun let81!p () (Poly Int) (PAdd let80!p let79!p))
(define-fun let82!p () (Poly Int) (PMul let55!p let81!p))
(define-fun let83!p () (Poly Int) (PAdd let82!p let78!p))
(define-fun let84!p () (Poly Int) (PNeg let83!p))
(define-fun let89!p () (Poly Int) (PMul let88!p let84!p))
(define-fun let90!p () (Poly Int) (PAdd let89!p let83!p))
(define-fun let38!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let37!p let36!p) let34!p) let32!p) let30!p) let28!p) let26!p) let24!p))
(define-fun let22!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let21!p let20!p) let17!p) let14!p) let11!p) let8!p) let5!p) let2!p))
; native part
(assert (>= fresh_pf26_shift_bit7 0)) ; native 0
(assert (< fresh_pf26_shift_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf25_shift_bit6 0)) ; native 2
(assert (< fresh_pf25_shift_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf24_shift_bit5 0)) ; native 4
(assert (< fresh_pf24_shift_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf23_shift_bit4 0)) ; native 6
(assert (< fresh_pf23_shift_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf22_shift_bit3 0)) ; native 8
(assert (< fresh_pf22_shift_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf21_shift_bit2 0)) ; native 10
(assert (< fresh_pf21_shift_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf20_shift_bit1 0)) ; native 12
(assert (< fresh_pf20_shift_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf19_shift_bit0 0)) ; native 14
(assert (< fresh_pf19_shift_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf9_shift_bit7 0)) ; native 16
(assert (< fresh_pf9_shift_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf8_shift_bit6 0)) ; native 18
(assert (< fresh_pf8_shift_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf7_shift_bit5 0)) ; native 20
(assert (< fresh_pf7_shift_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf6_shift_bit4 0)) ; native 22
(assert (< fresh_pf6_shift_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf5_shift_bit3 0)) ; native 24
(assert (< fresh_pf5_shift_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf4_shift_bit2 0)) ; native 26
(assert (< fresh_pf4_shift_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf3_shift_bit1 0)) ; native 28
(assert (< fresh_pf3_shift_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf2_shift_bit0 0)) ; native 30
(assert (< fresh_pf2_shift_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= b_def_2_bit7 0)) ; native 32
(assert (< b_def_2_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= b_def_1_bit7 0)) ; native 34
(assert (< b_def_1_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= b_def_2_bit6 0)) ; native 36
(assert (< b_def_2_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= b_def_1_bit6 0)) ; native 38
(assert (< b_def_1_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= b_def_2_bit5 0)) ; native 40
(assert (< b_def_2_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= b_def_1_bit5 0)) ; native 42
(assert (< b_def_1_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= b_def_2_bit4 0)) ; native 44
(assert (< b_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= b_def_1_bit4 0)) ; native 46
(assert (< b_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= b_def_2_bit3 0)) ; native 48
(assert (< b_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= b_def_1_bit3 0)) ; native 50
(assert (< b_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= b_def_2_bit2 0)) ; native 52
(assert (< b_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= b_def_1_bit2 0)) ; native 54
(assert (< b_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= b_def_2_bit1 0)) ; native 56
(assert (< b_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= b_def_1_bit1 0)) ; native 58
(assert (< b_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= b_def_2_bit0 0)) ; native 60
(assert (< b_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= b_def_1_bit0 0)) ; native 62
(assert (< b_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= a_def_2_uint 0)) ; native 64
(assert (< a_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= a_def_1_uint 0)) ; native 66
(assert (< a_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= fresh_pf18_is_zero 0)) ; native 68
(assert (< fresh_pf18_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= fresh_pf33_shift_bit14 0)) ; native 70
(assert (< fresh_pf33_shift_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= fresh_pf32_shift_bit13 0)) ; native 72
(assert (< fresh_pf32_shift_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= fresh_pf31_shift_bit12 0)) ; native 74
(assert (< fresh_pf31_shift_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert (>= fresh_pf30_shift_bit11 0)) ; native 76
(assert (< fresh_pf30_shift_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 77
(assert (>= fresh_pf29_shift_bit10 0)) ; native 78
(assert (< fresh_pf29_shift_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 79
(assert (>= fresh_pf28_shift_bit9 0)) ; native 80
(assert (< fresh_pf28_shift_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 81
(assert (>= fresh_pf27_shift_bit8 0)) ; native 82
(assert (< fresh_pf27_shift_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 83
(assert (>= fresh_pf17_is_zero_inv 0)) ; native 84
(assert (< fresh_pf17_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 85
(assert (>= fresh_pf1_is_zero 0)) ; native 86
(assert (< fresh_pf1_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 87
(assert (>= fresh_pf16_shift_bit14 0)) ; native 88
(assert (< fresh_pf16_shift_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 89
(assert (>= fresh_pf15_shift_bit13 0)) ; native 90
(assert (< fresh_pf15_shift_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 91
(assert (>= fresh_pf14_shift_bit12 0)) ; native 92
(assert (< fresh_pf14_shift_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 93
(assert (>= fresh_pf13_shift_bit11 0)) ; native 94
(assert (< fresh_pf13_shift_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 95
(assert (>= fresh_pf12_shift_bit10 0)) ; native 96
(assert (< fresh_pf12_shift_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 97
(assert (>= fresh_pf11_shift_bit9 0)) ; native 98
(assert (< fresh_pf11_shift_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 99
(assert (>= fresh_pf10_shift_bit8 0)) ; native 100
(assert (< fresh_pf10_shift_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 101
(assert (>= fresh_pf0_is_zero_inv 0)) ; native 102
(assert (< fresh_pf0_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 103
(assert let224) ; native 104
(assert let221) ; native 105
(assert let218) ; native 106
(assert let216) ; native 107
(assert let214) ; native 108
(assert let212) ; native 109
(assert let210) ; native 110
(assert let208) ; native 111
(assert let206) ; native 112
(assert let204) ; native 113
(assert let202) ; native 114
(assert let200) ; native 115
(assert let198) ; native 116
(assert let196) ; native 117
(assert let194) ; native 118
(assert let192) ; native 119
(assert let190) ; native 120
(assert let188) ; native 121
(assert let150) ; native 122
(assert let147) ; native 123
(assert let143) ; native 124
(assert let141) ; native 125
(assert let139) ; native 126
(assert let137) ; native 127
(assert let135) ; native 128
(assert let133) ; native 129
(assert let131) ; native 130
(assert let129) ; native 131
(assert let127) ; native 132
(assert let125) ; native 133
(assert let123) ; native 134
(assert let121) ; native 135
(assert let119) ; native 136
(assert let117) ; native 137
(assert let115) ; native 138
(assert let113) ; native 139
(assert let67) ; native 140
(assert let63) ; native 141
(assert let60) ; native 142
(assert let57) ; native 143
(assert let54) ; native 144
(assert let51) ; native 145
(assert let48) ; native 146
(assert let45) ; native 147
(assert let42) ; native 148
(assert (not let39)) ; native 149
; algebraic part
(assert (eqmodP1 let223!p let170!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 104
(assert (eqmodP1 let220!p let144!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 105
(assert (eqmodP1 let217!p let37!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 106
(assert (eqmodP1 let215!p let35!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 107
(assert (eqmodP1 let213!p let33!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 108
(assert (eqmodP1 let211!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 109
(assert (eqmodP1 let209!p let29!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 110
(assert (eqmodP1 let207!p let27!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 111
(assert (eqmodP1 let205!p let25!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 112
(assert (eqmodP1 let203!p let23!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 113
(assert (eqmodP1 let201!p let185!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 114
(assert (eqmodP1 let199!p let183!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 115
(assert (eqmodP1 let197!p let181!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 116
(assert (eqmodP1 let195!p let179!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 117
(assert (eqmodP1 let193!p let177!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 118
(assert (eqmodP1 let191!p let175!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 119
(assert (eqmodP1 let189!p let173!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 120
(assert (eqmodP1 let187!p let172!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 121
(assert (eqmodP1 let149!p let88!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 122
(assert (eqmodP1 let146!p let144!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 123
(assert (eqmodP1 let142!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 124
(assert (eqmodP1 let140!p let19!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 125
(assert (eqmodP1 let138!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 126
(assert (eqmodP1 let136!p let13!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 127
(assert (eqmodP1 let134!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 128
(assert (eqmodP1 let132!p let7!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 129
(assert (eqmodP1 let130!p let4!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 130
(assert (eqmodP1 let128!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 131
(assert (eqmodP1 let126!p let110!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 132
(assert (eqmodP1 let124!p let107!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 133
(assert (eqmodP1 let122!p let104!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 134
(assert (eqmodP1 let120!p let101!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 135
(assert (eqmodP1 let118!p let98!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 136
(assert (eqmodP1 let116!p let95!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 137
(assert (eqmodP1 let114!p let92!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 138
(assert (eqmodP1 let112!p let90!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 139
(assert (eqmodP1 let66!p let65!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 140
(assert (eqmodP1 let62!p let61!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 141
(assert (eqmodP1 let59!p let58!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 142
(assert (eqmodP1 let56!p let55!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 143
(assert (eqmodP1 let53!p let52!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 144
(assert (eqmodP1 let50!p let49!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 145
(assert (eqmodP1 let47!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 146
(assert (eqmodP1 let44!p let43!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 147
(assert (eqmodP1 let41!p let40!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 148
(assert (not (eqmodP1 let38!p let22!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 149
(check-sat)
(exit)
