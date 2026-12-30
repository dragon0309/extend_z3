; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvshl_7.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 42/42/42/42 disj 0/0/0/0 neg 1/1/1/1 other 96/0/96/0; selectors 0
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
(declare-fun fresh_pf24_shift_bit6 () Int)
(declare-fun fresh_pf23_shift_bit5 () Int)
(declare-fun fresh_pf22_shift_bit4 () Int)
(declare-fun fresh_pf21_shift_bit3 () Int)
(declare-fun fresh_pf20_shift_bit2 () Int)
(declare-fun fresh_pf19_shift_bit1 () Int)
(declare-fun fresh_pf18_shift_bit0 () Int)
(declare-fun fresh_pf8_shift_bit6 () Int)
(declare-fun fresh_pf7_shift_bit5 () Int)
(declare-fun fresh_pf6_shift_bit4 () Int)
(declare-fun fresh_pf5_shift_bit3 () Int)
(declare-fun fresh_pf4_shift_bit2 () Int)
(declare-fun fresh_pf3_shift_bit1 () Int)
(declare-fun fresh_pf2_shift_bit0 () Int)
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
(declare-fun fresh_pf17_is_zero () Int)
(declare-fun fresh_pf31_shift_bit13 () Int)
(declare-fun fresh_pf30_shift_bit12 () Int)
(declare-fun fresh_pf29_shift_bit11 () Int)
(declare-fun fresh_pf28_shift_bit10 () Int)
(declare-fun fresh_pf27_shift_bit9 () Int)
(declare-fun fresh_pf26_shift_bit8 () Int)
(declare-fun fresh_pf25_shift_bit7 () Int)
(declare-fun fresh_pf16_is_zero_inv () Int)
(declare-fun fresh_pf1_is_zero () Int)
(declare-fun fresh_pf15_shift_bit13 () Int)
(declare-fun fresh_pf14_shift_bit12 () Int)
(declare-fun fresh_pf13_shift_bit11 () Int)
(declare-fun fresh_pf12_shift_bit10 () Int)
(declare-fun fresh_pf11_shift_bit9 () Int)
(declare-fun fresh_pf10_shift_bit8 () Int)
(declare-fun fresh_pf9_shift_bit7 () Int)
(declare-fun fresh_pf0_is_zero_inv () Int)
(define-fun let0 () Int 64)
(define-fun let1 () Int fresh_pf24_shift_bit6)
(define-fun let2 () Int (* let1 let0))
(define-fun let3 () Int 32)
(define-fun let4 () Int fresh_pf23_shift_bit5)
(define-fun let5 () Int (* let4 let3))
(define-fun let6 () Int 16)
(define-fun let7 () Int fresh_pf22_shift_bit4)
(define-fun let8 () Int (* let7 let6))
(define-fun let9 () Int 8)
(define-fun let10 () Int fresh_pf21_shift_bit3)
(define-fun let11 () Int (* let10 let9))
(define-fun let12 () Int 4)
(define-fun let13 () Int fresh_pf20_shift_bit2)
(define-fun let14 () Int (* let13 let12))
(define-fun let15 () Int 2)
(define-fun let16 () Int fresh_pf19_shift_bit1)
(define-fun let17 () Int (* let16 let15))
(define-fun let18 () Int fresh_pf18_shift_bit0)
(define-fun let19 () Int (+ let18 let17 let14 let11 let8 let5 let2))
(define-fun let20 () Int fresh_pf8_shift_bit6)
(define-fun let21 () Int (* let20 let0))
(define-fun let22 () Int fresh_pf7_shift_bit5)
(define-fun let23 () Int (* let22 let3))
(define-fun let24 () Int fresh_pf6_shift_bit4)
(define-fun let25 () Int (* let24 let6))
(define-fun let26 () Int fresh_pf5_shift_bit3)
(define-fun let27 () Int (* let26 let9))
(define-fun let28 () Int fresh_pf4_shift_bit2)
(define-fun let29 () Int (* let28 let12))
(define-fun let30 () Int fresh_pf3_shift_bit1)
(define-fun let31 () Int (* let30 let15))
(define-fun let32 () Int fresh_pf2_shift_bit0)
(define-fun let33 () Int (+ let32 let31 let29 let27 let25 let23 let21))
(define-fun let34 () Bool (= (mod (- let33 let19) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let35 () Int b_def_2_bit6)
(define-fun let36 () Int b_def_1_bit6)
(define-fun let37 () Bool (= (mod (- let36 let35) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let38 () Int b_def_2_bit5)
(define-fun let39 () Int b_def_1_bit5)
(define-fun let40 () Bool (= (mod (- let39 let38) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Int b_def_2_bit4)
(define-fun let42 () Int b_def_1_bit4)
(define-fun let43 () Bool (= (mod (- let42 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let44 () Int b_def_2_bit3)
(define-fun let45 () Int b_def_1_bit3)
(define-fun let46 () Bool (= (mod (- let45 let44) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let47 () Int b_def_2_bit2)
(define-fun let48 () Int b_def_1_bit2)
(define-fun let49 () Bool (= (mod (- let48 let47) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let50 () Int b_def_2_bit1)
(define-fun let51 () Int b_def_1_bit1)
(define-fun let52 () Bool (= (mod (- let51 let50) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let53 () Int b_def_2_bit0)
(define-fun let54 () Int b_def_1_bit0)
(define-fun let55 () Bool (= (mod (- let54 let53) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let56 () Bool (and let55 let52 let49 let46 let43 let40 let37))
(define-fun let57 () Int a_def_2_uint)
(define-fun let58 () Int a_def_1_uint)
(define-fun let59 () Bool (= (mod (- let58 let57) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let60 () Bool (and let59 let56))
(define-fun let61 () Int (- let57))
(define-fun let62 () Int (* let57 let15))
(define-fun let63 () Int (+ let62 let61))
(define-fun let64 () Int (* let53 let63))
(define-fun let65 () Int (+ let64 let57))
(define-fun let66 () Int (- let65))
(define-fun let67 () Int (* let65 let12))
(define-fun let68 () Int (+ let67 let66))
(define-fun let69 () Int (* let50 let68))
(define-fun let70 () Int (+ let69 let65))
(define-fun let71 () Int (- let70))
(define-fun let72 () Int (* let70 let6))
(define-fun let73 () Int (+ let72 let71))
(define-fun let74 () Int (* let47 let73))
(define-fun let75 () Int (+ let74 let70))
(define-fun let76 () Int (- let75))
(define-fun let77 () Int 1)
(define-fun let78 () Int fresh_pf17_is_zero)
(define-fun let79 () Int (- let78))
(define-fun let80 () Int (+ let79 let77))
(define-fun let81 () Int (* let80 let76))
(define-fun let82 () Int (+ let81 let75))
(define-fun let83 () Int 8192)
(define-fun let84 () Int fresh_pf31_shift_bit13)
(define-fun let85 () Int (* let84 let83))
(define-fun let86 () Int 4096)
(define-fun let87 () Int fresh_pf30_shift_bit12)
(define-fun let88 () Int (* let87 let86))
(define-fun let89 () Int 2048)
(define-fun let90 () Int fresh_pf29_shift_bit11)
(define-fun let91 () Int (* let90 let89))
(define-fun let92 () Int 1024)
(define-fun let93 () Int fresh_pf28_shift_bit10)
(define-fun let94 () Int (* let93 let92))
(define-fun let95 () Int 512)
(define-fun let96 () Int fresh_pf27_shift_bit9)
(define-fun let97 () Int (* let96 let95))
(define-fun let98 () Int 256)
(define-fun let99 () Int fresh_pf26_shift_bit8)
(define-fun let100 () Int (* let99 let98))
(define-fun let101 () Int 128)
(define-fun let102 () Int fresh_pf25_shift_bit7)
(define-fun let103 () Int (* let102 let101))
(define-fun let104 () Int (+ let18 let17 let14 let11 let8 let5 let2 let103 let100 let97 let94 let91 let88 let85))
(define-fun let105 () Bool (= (mod (- let104 let82) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let106 () Int (* let84 let84))
(define-fun let107 () Bool (= (mod (- let106 let84) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let108 () Int (* let87 let87))
(define-fun let109 () Bool (= (mod (- let108 let87) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let110 () Int (* let90 let90))
(define-fun let111 () Bool (= (mod (- let110 let90) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let112 () Int (* let93 let93))
(define-fun let113 () Bool (= (mod (- let112 let93) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let114 () Int (* let96 let96))
(define-fun let115 () Bool (= (mod (- let114 let96) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let116 () Int (* let99 let99))
(define-fun let117 () Bool (= (mod (- let116 let99) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let118 () Int (* let102 let102))
(define-fun let119 () Bool (= (mod (- let118 let102) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let120 () Int (* let1 let1))
(define-fun let121 () Bool (= (mod (- let120 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let122 () Int (* let4 let4))
(define-fun let123 () Bool (= (mod (- let122 let4) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let124 () Int (* let7 let7))
(define-fun let125 () Bool (= (mod (- let124 let7) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let126 () Int (* let10 let10))
(define-fun let127 () Bool (= (mod (- let126 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let128 () Int (* let13 let13))
(define-fun let129 () Bool (= (mod (- let128 let13) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let130 () Int (* let16 let16))
(define-fun let131 () Bool (= (mod (- let130 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let132 () Int (* let18 let18))
(define-fun let133 () Bool (= (mod (- let132 let18) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let134 () Int 0)
(define-fun let135 () Int (+ let44 let41 let38 let35))
(define-fun let136 () Int (* let78 let135))
(define-fun let137 () Bool (= (mod (- let136 let134) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let138 () Int fresh_pf16_is_zero_inv)
(define-fun let139 () Int (* let138 let135))
(define-fun let140 () Bool (= (mod (- let139 let80) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let141 () Bool (and let140 let137 let133 let131 let129 let127 let125 let123 let121 let119 let117 let115 let113 let111 let109 let107 let105))
(define-fun let142 () Int (- let58))
(define-fun let143 () Int (* let58 let15))
(define-fun let144 () Int (+ let143 let142))
(define-fun let145 () Int (* let54 let144))
(define-fun let146 () Int (+ let145 let58))
(define-fun let147 () Int (- let146))
(define-fun let148 () Int (* let146 let12))
(define-fun let149 () Int (+ let148 let147))
(define-fun let150 () Int (* let51 let149))
(define-fun let151 () Int (+ let150 let146))
(define-fun let152 () Int (- let151))
(define-fun let153 () Int (* let151 let6))
(define-fun let154 () Int (+ let153 let152))
(define-fun let155 () Int (* let48 let154))
(define-fun let156 () Int (+ let155 let151))
(define-fun let157 () Int (- let156))
(define-fun let158 () Int fresh_pf1_is_zero)
(define-fun let159 () Int (- let158))
(define-fun let160 () Int (+ let159 let77))
(define-fun let161 () Int (* let160 let157))
(define-fun let162 () Int (+ let161 let156))
(define-fun let163 () Int fresh_pf15_shift_bit13)
(define-fun let164 () Int (* let163 let83))
(define-fun let165 () Int fresh_pf14_shift_bit12)
(define-fun let166 () Int (* let165 let86))
(define-fun let167 () Int fresh_pf13_shift_bit11)
(define-fun let168 () Int (* let167 let89))
(define-fun let169 () Int fresh_pf12_shift_bit10)
(define-fun let170 () Int (* let169 let92))
(define-fun let171 () Int fresh_pf11_shift_bit9)
(define-fun let172 () Int (* let171 let95))
(define-fun let173 () Int fresh_pf10_shift_bit8)
(define-fun let174 () Int (* let173 let98))
(define-fun let175 () Int fresh_pf9_shift_bit7)
(define-fun let176 () Int (* let175 let101))
(define-fun let177 () Int (+ let32 let31 let29 let27 let25 let23 let21 let176 let174 let172 let170 let168 let166 let164))
(define-fun let178 () Bool (= (mod (- let177 let162) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let179 () Int (* let163 let163))
(define-fun let180 () Bool (= (mod (- let179 let163) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let181 () Int (* let165 let165))
(define-fun let182 () Bool (= (mod (- let181 let165) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let183 () Int (* let167 let167))
(define-fun let184 () Bool (= (mod (- let183 let167) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let185 () Int (* let169 let169))
(define-fun let186 () Bool (= (mod (- let185 let169) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let187 () Int (* let171 let171))
(define-fun let188 () Bool (= (mod (- let187 let171) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let189 () Int (* let173 let173))
(define-fun let190 () Bool (= (mod (- let189 let173) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let191 () Int (* let175 let175))
(define-fun let192 () Bool (= (mod (- let191 let175) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let193 () Int (* let20 let20))
(define-fun let194 () Bool (= (mod (- let193 let20) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let195 () Int (* let22 let22))
(define-fun let196 () Bool (= (mod (- let195 let22) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let197 () Int (* let24 let24))
(define-fun let198 () Bool (= (mod (- let197 let24) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let199 () Int (* let26 let26))
(define-fun let200 () Bool (= (mod (- let199 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let201 () Int (* let28 let28))
(define-fun let202 () Bool (= (mod (- let201 let28) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let203 () Int (* let30 let30))
(define-fun let204 () Bool (= (mod (- let203 let30) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let205 () Int (* let32 let32))
(define-fun let206 () Bool (= (mod (- let205 let32) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let207 () Int (+ let45 let42 let39 let36))
(define-fun let208 () Int (* let158 let207))
(define-fun let209 () Bool (= (mod (- let208 let134) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let210 () Int fresh_pf0_is_zero_inv)
(define-fun let211 () Int (* let210 let207))
(define-fun let212 () Bool (= (mod (- let211 let160) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let213 () Bool (and let212 let209 let206 let204 let202 let200 let198 let196 let194 let192 let190 let188 let186 let184 let182 let180 let178))
(define-fun let214 () Bool (and let213 let141 let60))
(define-fun let215 () Bool (=> let214 let34))
(define-fun let216 () Bool (not let215))
(define-fun let210!p () (Poly Int) (PConst fresh_pf0_is_zero_inv))
(define-fun let45!p () (Poly Int) (PConst b_def_1_bit3))
(define-fun let42!p () (Poly Int) (PConst b_def_1_bit4))
(define-fun let39!p () (Poly Int) (PConst b_def_1_bit5))
(define-fun let36!p () (Poly Int) (PConst b_def_1_bit6))
(define-fun let207!p () (Poly Int) (PAdd (PAdd (PAdd let45!p let42!p) let39!p) let36!p))
(define-fun let211!p () (Poly Int) (PMul let210!p let207!p))
(define-fun let158!p () (Poly Int) (PConst fresh_pf1_is_zero))
(define-fun let159!p () (Poly Int) (PNeg let158!p))
(define-fun let77!p () (Poly Int) (PConst 1))
(define-fun let160!p () (Poly Int) (PAdd let159!p let77!p))
(define-fun let208!p () (Poly Int) (PMul let158!p let207!p))
(define-fun let134!p () (Poly Int) (PConst 0))
(define-fun let32!p () (Poly Int) (PConst fresh_pf2_shift_bit0))
(define-fun let205!p () (Poly Int) (PMul let32!p let32!p))
(define-fun let30!p () (Poly Int) (PConst fresh_pf3_shift_bit1))
(define-fun let203!p () (Poly Int) (PMul let30!p let30!p))
(define-fun let28!p () (Poly Int) (PConst fresh_pf4_shift_bit2))
(define-fun let201!p () (Poly Int) (PMul let28!p let28!p))
(define-fun let26!p () (Poly Int) (PConst fresh_pf5_shift_bit3))
(define-fun let199!p () (Poly Int) (PMul let26!p let26!p))
(define-fun let24!p () (Poly Int) (PConst fresh_pf6_shift_bit4))
(define-fun let197!p () (Poly Int) (PMul let24!p let24!p))
(define-fun let22!p () (Poly Int) (PConst fresh_pf7_shift_bit5))
(define-fun let195!p () (Poly Int) (PMul let22!p let22!p))
(define-fun let20!p () (Poly Int) (PConst fresh_pf8_shift_bit6))
(define-fun let193!p () (Poly Int) (PMul let20!p let20!p))
(define-fun let175!p () (Poly Int) (PConst fresh_pf9_shift_bit7))
(define-fun let191!p () (Poly Int) (PMul let175!p let175!p))
(define-fun let173!p () (Poly Int) (PConst fresh_pf10_shift_bit8))
(define-fun let189!p () (Poly Int) (PMul let173!p let173!p))
(define-fun let171!p () (Poly Int) (PConst fresh_pf11_shift_bit9))
(define-fun let187!p () (Poly Int) (PMul let171!p let171!p))
(define-fun let169!p () (Poly Int) (PConst fresh_pf12_shift_bit10))
(define-fun let185!p () (Poly Int) (PMul let169!p let169!p))
(define-fun let167!p () (Poly Int) (PConst fresh_pf13_shift_bit11))
(define-fun let183!p () (Poly Int) (PMul let167!p let167!p))
(define-fun let165!p () (Poly Int) (PConst fresh_pf14_shift_bit12))
(define-fun let181!p () (Poly Int) (PMul let165!p let165!p))
(define-fun let163!p () (Poly Int) (PConst fresh_pf15_shift_bit13))
(define-fun let179!p () (Poly Int) (PMul let163!p let163!p))
(define-fun let15!p () (Poly Int) (PConst 2))
(define-fun let31!p () (Poly Int) (PMul let30!p let15!p))
(define-fun let12!p () (Poly Int) (PConst 4))
(define-fun let29!p () (Poly Int) (PMul let28!p let12!p))
(define-fun let9!p () (Poly Int) (PConst 8))
(define-fun let27!p () (Poly Int) (PMul let26!p let9!p))
(define-fun let6!p () (Poly Int) (PConst 16))
(define-fun let25!p () (Poly Int) (PMul let24!p let6!p))
(define-fun let3!p () (Poly Int) (PConst 32))
(define-fun let23!p () (Poly Int) (PMul let22!p let3!p))
(define-fun let0!p () (Poly Int) (PConst 64))
(define-fun let21!p () (Poly Int) (PMul let20!p let0!p))
(define-fun let101!p () (Poly Int) (PConst 128))
(define-fun let176!p () (Poly Int) (PMul let175!p let101!p))
(define-fun let98!p () (Poly Int) (PConst 256))
(define-fun let174!p () (Poly Int) (PMul let173!p let98!p))
(define-fun let95!p () (Poly Int) (PConst 512))
(define-fun let172!p () (Poly Int) (PMul let171!p let95!p))
(define-fun let92!p () (Poly Int) (PConst 1024))
(define-fun let170!p () (Poly Int) (PMul let169!p let92!p))
(define-fun let89!p () (Poly Int) (PConst 2048))
(define-fun let168!p () (Poly Int) (PMul let167!p let89!p))
(define-fun let86!p () (Poly Int) (PConst 4096))
(define-fun let166!p () (Poly Int) (PMul let165!p let86!p))
(define-fun let83!p () (Poly Int) (PConst 8192))
(define-fun let164!p () (Poly Int) (PMul let163!p let83!p))
(define-fun let177!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let32!p let31!p) let29!p) let27!p) let25!p) let23!p) let21!p) let176!p) let174!p) let172!p) let170!p) let168!p) let166!p) let164!p))
(define-fun let48!p () (Poly Int) (PConst b_def_1_bit2))
(define-fun let51!p () (Poly Int) (PConst b_def_1_bit1))
(define-fun let54!p () (Poly Int) (PConst b_def_1_bit0))
(define-fun let58!p () (Poly Int) (PConst a_def_1_uint))
(define-fun let143!p () (Poly Int) (PMul let58!p let15!p))
(define-fun let142!p () (Poly Int) (PNeg let58!p))
(define-fun let144!p () (Poly Int) (PAdd let143!p let142!p))
(define-fun let145!p () (Poly Int) (PMul let54!p let144!p))
(define-fun let146!p () (Poly Int) (PAdd let145!p let58!p))
(define-fun let148!p () (Poly Int) (PMul let146!p let12!p))
(define-fun let147!p () (Poly Int) (PNeg let146!p))
(define-fun let149!p () (Poly Int) (PAdd let148!p let147!p))
(define-fun let150!p () (Poly Int) (PMul let51!p let149!p))
(define-fun let151!p () (Poly Int) (PAdd let150!p let146!p))
(define-fun let153!p () (Poly Int) (PMul let151!p let6!p))
(define-fun let152!p () (Poly Int) (PNeg let151!p))
(define-fun let154!p () (Poly Int) (PAdd let153!p let152!p))
(define-fun let155!p () (Poly Int) (PMul let48!p let154!p))
(define-fun let156!p () (Poly Int) (PAdd let155!p let151!p))
(define-fun let157!p () (Poly Int) (PNeg let156!p))
(define-fun let161!p () (Poly Int) (PMul let160!p let157!p))
(define-fun let162!p () (Poly Int) (PAdd let161!p let156!p))
(define-fun let138!p () (Poly Int) (PConst fresh_pf16_is_zero_inv))
(define-fun let44!p () (Poly Int) (PConst b_def_2_bit3))
(define-fun let41!p () (Poly Int) (PConst b_def_2_bit4))
(define-fun let38!p () (Poly Int) (PConst b_def_2_bit5))
(define-fun let35!p () (Poly Int) (PConst b_def_2_bit6))
(define-fun let135!p () (Poly Int) (PAdd (PAdd (PAdd let44!p let41!p) let38!p) let35!p))
(define-fun let139!p () (Poly Int) (PMul let138!p let135!p))
(define-fun let78!p () (Poly Int) (PConst fresh_pf17_is_zero))
(define-fun let79!p () (Poly Int) (PNeg let78!p))
(define-fun let80!p () (Poly Int) (PAdd let79!p let77!p))
(define-fun let136!p () (Poly Int) (PMul let78!p let135!p))
(define-fun let18!p () (Poly Int) (PConst fresh_pf18_shift_bit0))
(define-fun let132!p () (Poly Int) (PMul let18!p let18!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf19_shift_bit1))
(define-fun let130!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let13!p () (Poly Int) (PConst fresh_pf20_shift_bit2))
(define-fun let128!p () (Poly Int) (PMul let13!p let13!p))
(define-fun let10!p () (Poly Int) (PConst fresh_pf21_shift_bit3))
(define-fun let126!p () (Poly Int) (PMul let10!p let10!p))
(define-fun let7!p () (Poly Int) (PConst fresh_pf22_shift_bit4))
(define-fun let124!p () (Poly Int) (PMul let7!p let7!p))
(define-fun let4!p () (Poly Int) (PConst fresh_pf23_shift_bit5))
(define-fun let122!p () (Poly Int) (PMul let4!p let4!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf24_shift_bit6))
(define-fun let120!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let102!p () (Poly Int) (PConst fresh_pf25_shift_bit7))
(define-fun let118!p () (Poly Int) (PMul let102!p let102!p))
(define-fun let99!p () (Poly Int) (PConst fresh_pf26_shift_bit8))
(define-fun let116!p () (Poly Int) (PMul let99!p let99!p))
(define-fun let96!p () (Poly Int) (PConst fresh_pf27_shift_bit9))
(define-fun let114!p () (Poly Int) (PMul let96!p let96!p))
(define-fun let93!p () (Poly Int) (PConst fresh_pf28_shift_bit10))
(define-fun let112!p () (Poly Int) (PMul let93!p let93!p))
(define-fun let90!p () (Poly Int) (PConst fresh_pf29_shift_bit11))
(define-fun let110!p () (Poly Int) (PMul let90!p let90!p))
(define-fun let87!p () (Poly Int) (PConst fresh_pf30_shift_bit12))
(define-fun let108!p () (Poly Int) (PMul let87!p let87!p))
(define-fun let84!p () (Poly Int) (PConst fresh_pf31_shift_bit13))
(define-fun let106!p () (Poly Int) (PMul let84!p let84!p))
(define-fun let17!p () (Poly Int) (PMul let16!p let15!p))
(define-fun let14!p () (Poly Int) (PMul let13!p let12!p))
(define-fun let11!p () (Poly Int) (PMul let10!p let9!p))
(define-fun let8!p () (Poly Int) (PMul let7!p let6!p))
(define-fun let5!p () (Poly Int) (PMul let4!p let3!p))
(define-fun let2!p () (Poly Int) (PMul let1!p let0!p))
(define-fun let103!p () (Poly Int) (PMul let102!p let101!p))
(define-fun let100!p () (Poly Int) (PMul let99!p let98!p))
(define-fun let97!p () (Poly Int) (PMul let96!p let95!p))
(define-fun let94!p () (Poly Int) (PMul let93!p let92!p))
(define-fun let91!p () (Poly Int) (PMul let90!p let89!p))
(define-fun let88!p () (Poly Int) (PMul let87!p let86!p))
(define-fun let85!p () (Poly Int) (PMul let84!p let83!p))
(define-fun let104!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let18!p let17!p) let14!p) let11!p) let8!p) let5!p) let2!p) let103!p) let100!p) let97!p) let94!p) let91!p) let88!p) let85!p))
(define-fun let47!p () (Poly Int) (PConst b_def_2_bit2))
(define-fun let50!p () (Poly Int) (PConst b_def_2_bit1))
(define-fun let53!p () (Poly Int) (PConst b_def_2_bit0))
(define-fun let57!p () (Poly Int) (PConst a_def_2_uint))
(define-fun let62!p () (Poly Int) (PMul let57!p let15!p))
(define-fun let61!p () (Poly Int) (PNeg let57!p))
(define-fun let63!p () (Poly Int) (PAdd let62!p let61!p))
(define-fun let64!p () (Poly Int) (PMul let53!p let63!p))
(define-fun let65!p () (Poly Int) (PAdd let64!p let57!p))
(define-fun let67!p () (Poly Int) (PMul let65!p let12!p))
(define-fun let66!p () (Poly Int) (PNeg let65!p))
(define-fun let68!p () (Poly Int) (PAdd let67!p let66!p))
(define-fun let69!p () (Poly Int) (PMul let50!p let68!p))
(define-fun let70!p () (Poly Int) (PAdd let69!p let65!p))
(define-fun let72!p () (Poly Int) (PMul let70!p let6!p))
(define-fun let71!p () (Poly Int) (PNeg let70!p))
(define-fun let73!p () (Poly Int) (PAdd let72!p let71!p))
(define-fun let74!p () (Poly Int) (PMul let47!p let73!p))
(define-fun let75!p () (Poly Int) (PAdd let74!p let70!p))
(define-fun let76!p () (Poly Int) (PNeg let75!p))
(define-fun let81!p () (Poly Int) (PMul let80!p let76!p))
(define-fun let82!p () (Poly Int) (PAdd let81!p let75!p))
(define-fun let33!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let32!p let31!p) let29!p) let27!p) let25!p) let23!p) let21!p))
(define-fun let19!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let18!p let17!p) let14!p) let11!p) let8!p) let5!p) let2!p))
; native part
(assert (>= fresh_pf24_shift_bit6 0)) ; native 0
(assert (< fresh_pf24_shift_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf23_shift_bit5 0)) ; native 2
(assert (< fresh_pf23_shift_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf22_shift_bit4 0)) ; native 4
(assert (< fresh_pf22_shift_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf21_shift_bit3 0)) ; native 6
(assert (< fresh_pf21_shift_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf20_shift_bit2 0)) ; native 8
(assert (< fresh_pf20_shift_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf19_shift_bit1 0)) ; native 10
(assert (< fresh_pf19_shift_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf18_shift_bit0 0)) ; native 12
(assert (< fresh_pf18_shift_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf8_shift_bit6 0)) ; native 14
(assert (< fresh_pf8_shift_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf7_shift_bit5 0)) ; native 16
(assert (< fresh_pf7_shift_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf6_shift_bit4 0)) ; native 18
(assert (< fresh_pf6_shift_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf5_shift_bit3 0)) ; native 20
(assert (< fresh_pf5_shift_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf4_shift_bit2 0)) ; native 22
(assert (< fresh_pf4_shift_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf3_shift_bit1 0)) ; native 24
(assert (< fresh_pf3_shift_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf2_shift_bit0 0)) ; native 26
(assert (< fresh_pf2_shift_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= b_def_2_bit6 0)) ; native 28
(assert (< b_def_2_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= b_def_1_bit6 0)) ; native 30
(assert (< b_def_1_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= b_def_2_bit5 0)) ; native 32
(assert (< b_def_2_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= b_def_1_bit5 0)) ; native 34
(assert (< b_def_1_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= b_def_2_bit4 0)) ; native 36
(assert (< b_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= b_def_1_bit4 0)) ; native 38
(assert (< b_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= b_def_2_bit3 0)) ; native 40
(assert (< b_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= b_def_1_bit3 0)) ; native 42
(assert (< b_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= b_def_2_bit2 0)) ; native 44
(assert (< b_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= b_def_1_bit2 0)) ; native 46
(assert (< b_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= b_def_2_bit1 0)) ; native 48
(assert (< b_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= b_def_1_bit1 0)) ; native 50
(assert (< b_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= b_def_2_bit0 0)) ; native 52
(assert (< b_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= b_def_1_bit0 0)) ; native 54
(assert (< b_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= a_def_2_uint 0)) ; native 56
(assert (< a_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= a_def_1_uint 0)) ; native 58
(assert (< a_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= fresh_pf17_is_zero 0)) ; native 60
(assert (< fresh_pf17_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= fresh_pf31_shift_bit13 0)) ; native 62
(assert (< fresh_pf31_shift_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= fresh_pf30_shift_bit12 0)) ; native 64
(assert (< fresh_pf30_shift_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= fresh_pf29_shift_bit11 0)) ; native 66
(assert (< fresh_pf29_shift_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= fresh_pf28_shift_bit10 0)) ; native 68
(assert (< fresh_pf28_shift_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= fresh_pf27_shift_bit9 0)) ; native 70
(assert (< fresh_pf27_shift_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= fresh_pf26_shift_bit8 0)) ; native 72
(assert (< fresh_pf26_shift_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= fresh_pf25_shift_bit7 0)) ; native 74
(assert (< fresh_pf25_shift_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert (>= fresh_pf16_is_zero_inv 0)) ; native 76
(assert (< fresh_pf16_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 77
(assert (>= fresh_pf1_is_zero 0)) ; native 78
(assert (< fresh_pf1_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 79
(assert (>= fresh_pf15_shift_bit13 0)) ; native 80
(assert (< fresh_pf15_shift_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 81
(assert (>= fresh_pf14_shift_bit12 0)) ; native 82
(assert (< fresh_pf14_shift_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 83
(assert (>= fresh_pf13_shift_bit11 0)) ; native 84
(assert (< fresh_pf13_shift_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 85
(assert (>= fresh_pf12_shift_bit10 0)) ; native 86
(assert (< fresh_pf12_shift_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 87
(assert (>= fresh_pf11_shift_bit9 0)) ; native 88
(assert (< fresh_pf11_shift_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 89
(assert (>= fresh_pf10_shift_bit8 0)) ; native 90
(assert (< fresh_pf10_shift_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 91
(assert (>= fresh_pf9_shift_bit7 0)) ; native 92
(assert (< fresh_pf9_shift_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 93
(assert (>= fresh_pf0_is_zero_inv 0)) ; native 94
(assert (< fresh_pf0_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 95
(assert let212) ; native 96
(assert let209) ; native 97
(assert let206) ; native 98
(assert let204) ; native 99
(assert let202) ; native 100
(assert let200) ; native 101
(assert let198) ; native 102
(assert let196) ; native 103
(assert let194) ; native 104
(assert let192) ; native 105
(assert let190) ; native 106
(assert let188) ; native 107
(assert let186) ; native 108
(assert let184) ; native 109
(assert let182) ; native 110
(assert let180) ; native 111
(assert let178) ; native 112
(assert let140) ; native 113
(assert let137) ; native 114
(assert let133) ; native 115
(assert let131) ; native 116
(assert let129) ; native 117
(assert let127) ; native 118
(assert let125) ; native 119
(assert let123) ; native 120
(assert let121) ; native 121
(assert let119) ; native 122
(assert let117) ; native 123
(assert let115) ; native 124
(assert let113) ; native 125
(assert let111) ; native 126
(assert let109) ; native 127
(assert let107) ; native 128
(assert let105) ; native 129
(assert let59) ; native 130
(assert let55) ; native 131
(assert let52) ; native 132
(assert let49) ; native 133
(assert let46) ; native 134
(assert let43) ; native 135
(assert let40) ; native 136
(assert let37) ; native 137
(assert (not let34)) ; native 138
; algebraic part
(assert (eqmodP1 let211!p let160!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 96
(assert (eqmodP1 let208!p let134!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 97
(assert (eqmodP1 let205!p let32!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 98
(assert (eqmodP1 let203!p let30!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 99
(assert (eqmodP1 let201!p let28!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 100
(assert (eqmodP1 let199!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 101
(assert (eqmodP1 let197!p let24!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 102
(assert (eqmodP1 let195!p let22!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 103
(assert (eqmodP1 let193!p let20!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 104
(assert (eqmodP1 let191!p let175!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 105
(assert (eqmodP1 let189!p let173!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 106
(assert (eqmodP1 let187!p let171!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 107
(assert (eqmodP1 let185!p let169!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 108
(assert (eqmodP1 let183!p let167!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 109
(assert (eqmodP1 let181!p let165!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 110
(assert (eqmodP1 let179!p let163!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 111
(assert (eqmodP1 let177!p let162!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 112
(assert (eqmodP1 let139!p let80!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 113
(assert (eqmodP1 let136!p let134!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 114
(assert (eqmodP1 let132!p let18!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 115
(assert (eqmodP1 let130!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 116
(assert (eqmodP1 let128!p let13!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 117
(assert (eqmodP1 let126!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 118
(assert (eqmodP1 let124!p let7!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 119
(assert (eqmodP1 let122!p let4!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 120
(assert (eqmodP1 let120!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 121
(assert (eqmodP1 let118!p let102!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 122
(assert (eqmodP1 let116!p let99!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 123
(assert (eqmodP1 let114!p let96!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 124
(assert (eqmodP1 let112!p let93!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 125
(assert (eqmodP1 let110!p let90!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 126
(assert (eqmodP1 let108!p let87!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 127
(assert (eqmodP1 let106!p let84!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 128
(assert (eqmodP1 let104!p let82!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 129
(assert (eqmodP1 let58!p let57!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 130
(assert (eqmodP1 let54!p let53!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 131
(assert (eqmodP1 let51!p let50!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 132
(assert (eqmodP1 let48!p let47!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 133
(assert (eqmodP1 let45!p let44!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 134
(assert (eqmodP1 let42!p let41!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 135
(assert (eqmodP1 let39!p let38!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 136
(assert (eqmodP1 let36!p let35!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 137
(assert (not (eqmodP1 let33!p let19!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 138
(check-sat)
(exit)
