; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvlshr_5.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 36/36/36/36 disj 0/0/0/0 neg 1/1/1/1 other 88/0/88/0; selectors 0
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
(declare-fun fresh_pf12_shift_bit0 () Int)
(declare-fun fresh_pf13_shift_bit1 () Int)
(declare-fun fresh_pf14_shift_bit2 () Int)
(declare-fun fresh_pf15_shift_bit3 () Int)
(declare-fun fresh_pf16_shift_bit4 () Int)
(declare-fun fresh_pf0_shift_bit0 () Int)
(declare-fun fresh_pf1_shift_bit1 () Int)
(declare-fun fresh_pf2_shift_bit2 () Int)
(declare-fun fresh_pf3_shift_bit3 () Int)
(declare-fun fresh_pf4_shift_bit4 () Int)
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
(declare-fun fresh_pf23_shift_bit11 () Int)
(declare-fun fresh_pf22_shift_bit10 () Int)
(declare-fun fresh_pf21_shift_bit9 () Int)
(declare-fun fresh_pf20_shift_bit8 () Int)
(declare-fun fresh_pf19_shift_bit7 () Int)
(declare-fun fresh_pf18_shift_bit6 () Int)
(declare-fun fresh_pf17_shift_bit5 () Int)
(declare-fun fresh_pf11_shift_bit11 () Int)
(declare-fun fresh_pf10_shift_bit10 () Int)
(declare-fun fresh_pf9_shift_bit9 () Int)
(declare-fun fresh_pf8_shift_bit8 () Int)
(declare-fun fresh_pf7_shift_bit7 () Int)
(declare-fun fresh_pf6_shift_bit6 () Int)
(declare-fun fresh_pf5_shift_bit5 () Int)
(define-fun let0 () Int 16)
(define-fun let1 () Int fresh_pf12_shift_bit0)
(define-fun let2 () Int (* let1 let0))
(define-fun let3 () Int 8)
(define-fun let4 () Int fresh_pf13_shift_bit1)
(define-fun let5 () Int (* let4 let3))
(define-fun let6 () Int 4)
(define-fun let7 () Int fresh_pf14_shift_bit2)
(define-fun let8 () Int (* let7 let6))
(define-fun let9 () Int 2)
(define-fun let10 () Int fresh_pf15_shift_bit3)
(define-fun let11 () Int (* let10 let9))
(define-fun let12 () Int fresh_pf16_shift_bit4)
(define-fun let13 () Int (+ let12 let11 let8 let5 let2))
(define-fun let14 () Int fresh_pf0_shift_bit0)
(define-fun let15 () Int (* let14 let0))
(define-fun let16 () Int fresh_pf1_shift_bit1)
(define-fun let17 () Int (* let16 let3))
(define-fun let18 () Int fresh_pf2_shift_bit2)
(define-fun let19 () Int (* let18 let6))
(define-fun let20 () Int fresh_pf3_shift_bit3)
(define-fun let21 () Int (* let20 let9))
(define-fun let22 () Int fresh_pf4_shift_bit4)
(define-fun let23 () Int (+ let22 let21 let19 let17 let15))
(define-fun let24 () Bool (= (mod (- let23 let13) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let25 () Int b_def_2_bit4)
(define-fun let26 () Int b_def_1_bit4)
(define-fun let27 () Bool (= (mod (- let26 let25) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let28 () Int b_def_2_bit3)
(define-fun let29 () Int b_def_1_bit3)
(define-fun let30 () Bool (= (mod (- let29 let28) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Int b_def_2_bit2)
(define-fun let32 () Int b_def_1_bit2)
(define-fun let33 () Bool (= (mod (- let32 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let34 () Int b_def_2_bit1)
(define-fun let35 () Int b_def_1_bit1)
(define-fun let36 () Bool (= (mod (- let35 let34) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let37 () Int b_def_2_bit0)
(define-fun let38 () Int b_def_1_bit0)
(define-fun let39 () Bool (= (mod (- let38 let37) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let40 () Bool (and let39 let36 let33 let30 let27))
(define-fun let41 () Int a_def_2_bit4)
(define-fun let42 () Int a_def_1_bit4)
(define-fun let43 () Bool (= (mod (- let42 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let44 () Int a_def_2_bit3)
(define-fun let45 () Int a_def_1_bit3)
(define-fun let46 () Bool (= (mod (- let45 let44) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let47 () Int a_def_2_bit2)
(define-fun let48 () Int a_def_1_bit2)
(define-fun let49 () Bool (= (mod (- let48 let47) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let50 () Int a_def_2_bit1)
(define-fun let51 () Int a_def_1_bit1)
(define-fun let52 () Bool (= (mod (- let51 let50) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let53 () Int a_def_2_bit0)
(define-fun let54 () Int a_def_1_bit0)
(define-fun let55 () Bool (= (mod (- let54 let53) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let56 () Bool (and let55 let52 let49 let46 let43))
(define-fun let57 () Bool (and let56 let40))
(define-fun let58 () Int (* let53 let0))
(define-fun let59 () Int (* let50 let3))
(define-fun let60 () Int (* let47 let6))
(define-fun let61 () Int (* let44 let9))
(define-fun let62 () Int (+ let41 let61 let60 let59 let58))
(define-fun let63 () Int (- let62))
(define-fun let64 () Int (* let62 let9))
(define-fun let65 () Int (+ let64 let63))
(define-fun let66 () Int (* let37 let65))
(define-fun let67 () Int (+ let66 let62))
(define-fun let68 () Int (- let67))
(define-fun let69 () Int (* let67 let6))
(define-fun let70 () Int (+ let69 let68))
(define-fun let71 () Int (* let34 let70))
(define-fun let72 () Int (+ let71 let67))
(define-fun let73 () Int (- let72))
(define-fun let74 () Int (* let72 let0))
(define-fun let75 () Int (+ let74 let73))
(define-fun let76 () Int (* let31 let75))
(define-fun let77 () Int (+ let76 let72))
(define-fun let78 () Int (- let77))
(define-fun let79 () Int 1)
(define-fun let80 () Int (- let25))
(define-fun let81 () Int (+ let80 let79))
(define-fun let82 () Int (- let28))
(define-fun let83 () Int (+ let82 let79))
(define-fun let84 () Int (* let83 let81))
(define-fun let85 () Int (- let84))
(define-fun let86 () Int (+ let85 let79))
(define-fun let87 () Int (* let86 let78))
(define-fun let88 () Int (+ let87 let77))
(define-fun let89 () Int 2048)
(define-fun let90 () Int fresh_pf23_shift_bit11)
(define-fun let91 () Int (* let90 let89))
(define-fun let92 () Int 1024)
(define-fun let93 () Int fresh_pf22_shift_bit10)
(define-fun let94 () Int (* let93 let92))
(define-fun let95 () Int 512)
(define-fun let96 () Int fresh_pf21_shift_bit9)
(define-fun let97 () Int (* let96 let95))
(define-fun let98 () Int 256)
(define-fun let99 () Int fresh_pf20_shift_bit8)
(define-fun let100 () Int (* let99 let98))
(define-fun let101 () Int 128)
(define-fun let102 () Int fresh_pf19_shift_bit7)
(define-fun let103 () Int (* let102 let101))
(define-fun let104 () Int 64)
(define-fun let105 () Int fresh_pf18_shift_bit6)
(define-fun let106 () Int (* let105 let104))
(define-fun let107 () Int 32)
(define-fun let108 () Int fresh_pf17_shift_bit5)
(define-fun let109 () Int (* let108 let107))
(define-fun let110 () Int (* let12 let0))
(define-fun let111 () Int (* let10 let3))
(define-fun let112 () Int (* let4 let9))
(define-fun let113 () Int (+ let1 let112 let8 let111 let110 let109 let106 let103 let100 let97 let94 let91))
(define-fun let114 () Bool (= (mod (- let113 let88) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let115 () Int (* let90 let90))
(define-fun let116 () Bool (= (mod (- let115 let90) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let117 () Int (* let93 let93))
(define-fun let118 () Bool (= (mod (- let117 let93) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let119 () Int (* let96 let96))
(define-fun let120 () Bool (= (mod (- let119 let96) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let121 () Int (* let99 let99))
(define-fun let122 () Bool (= (mod (- let121 let99) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let123 () Int (* let102 let102))
(define-fun let124 () Bool (= (mod (- let123 let102) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let125 () Int (* let105 let105))
(define-fun let126 () Bool (= (mod (- let125 let105) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let127 () Int (* let108 let108))
(define-fun let128 () Bool (= (mod (- let127 let108) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let129 () Int (* let12 let12))
(define-fun let130 () Bool (= (mod (- let129 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let131 () Int (* let10 let10))
(define-fun let132 () Bool (= (mod (- let131 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let133 () Int (* let7 let7))
(define-fun let134 () Bool (= (mod (- let133 let7) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let135 () Int (* let4 let4))
(define-fun let136 () Bool (= (mod (- let135 let4) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let137 () Int (* let1 let1))
(define-fun let138 () Bool (= (mod (- let137 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let139 () Bool (and let138 let136 let134 let132 let130 let128 let126 let124 let122 let120 let118 let116 let114))
(define-fun let140 () Int (* let54 let0))
(define-fun let141 () Int (* let51 let3))
(define-fun let142 () Int (* let48 let6))
(define-fun let143 () Int (* let45 let9))
(define-fun let144 () Int (+ let42 let143 let142 let141 let140))
(define-fun let145 () Int (- let144))
(define-fun let146 () Int (* let144 let9))
(define-fun let147 () Int (+ let146 let145))
(define-fun let148 () Int (* let38 let147))
(define-fun let149 () Int (+ let148 let144))
(define-fun let150 () Int (- let149))
(define-fun let151 () Int (* let149 let6))
(define-fun let152 () Int (+ let151 let150))
(define-fun let153 () Int (* let35 let152))
(define-fun let154 () Int (+ let153 let149))
(define-fun let155 () Int (- let154))
(define-fun let156 () Int (* let154 let0))
(define-fun let157 () Int (+ let156 let155))
(define-fun let158 () Int (* let32 let157))
(define-fun let159 () Int (+ let158 let154))
(define-fun let160 () Int (- let159))
(define-fun let161 () Int (- let26))
(define-fun let162 () Int (+ let161 let79))
(define-fun let163 () Int (- let29))
(define-fun let164 () Int (+ let163 let79))
(define-fun let165 () Int (* let164 let162))
(define-fun let166 () Int (- let165))
(define-fun let167 () Int (+ let166 let79))
(define-fun let168 () Int (* let167 let160))
(define-fun let169 () Int (+ let168 let159))
(define-fun let170 () Int fresh_pf11_shift_bit11)
(define-fun let171 () Int (* let170 let89))
(define-fun let172 () Int fresh_pf10_shift_bit10)
(define-fun let173 () Int (* let172 let92))
(define-fun let174 () Int fresh_pf9_shift_bit9)
(define-fun let175 () Int (* let174 let95))
(define-fun let176 () Int fresh_pf8_shift_bit8)
(define-fun let177 () Int (* let176 let98))
(define-fun let178 () Int fresh_pf7_shift_bit7)
(define-fun let179 () Int (* let178 let101))
(define-fun let180 () Int fresh_pf6_shift_bit6)
(define-fun let181 () Int (* let180 let104))
(define-fun let182 () Int fresh_pf5_shift_bit5)
(define-fun let183 () Int (* let182 let107))
(define-fun let184 () Int (* let22 let0))
(define-fun let185 () Int (* let20 let3))
(define-fun let186 () Int (* let16 let9))
(define-fun let187 () Int (+ let14 let186 let19 let185 let184 let183 let181 let179 let177 let175 let173 let171))
(define-fun let188 () Bool (= (mod (- let187 let169) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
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
(define-fun let203 () Int (* let22 let22))
(define-fun let204 () Bool (= (mod (- let203 let22) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let205 () Int (* let20 let20))
(define-fun let206 () Bool (= (mod (- let205 let20) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let207 () Int (* let18 let18))
(define-fun let208 () Bool (= (mod (- let207 let18) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let209 () Int (* let16 let16))
(define-fun let210 () Bool (= (mod (- let209 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let211 () Int (* let14 let14))
(define-fun let212 () Bool (= (mod (- let211 let14) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let213 () Bool (and let212 let210 let208 let206 let204 let202 let200 let198 let196 let194 let192 let190 let188))
(define-fun let214 () Bool (and let213 let139 let57))
(define-fun let215 () Bool (=> let214 let24))
(define-fun let216 () Bool (not let215))
(define-fun let14!p () (Poly Int) (PConst fresh_pf0_shift_bit0))
(define-fun let211!p () (Poly Int) (PMul let14!p let14!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf1_shift_bit1))
(define-fun let209!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let18!p () (Poly Int) (PConst fresh_pf2_shift_bit2))
(define-fun let207!p () (Poly Int) (PMul let18!p let18!p))
(define-fun let20!p () (Poly Int) (PConst fresh_pf3_shift_bit3))
(define-fun let205!p () (Poly Int) (PMul let20!p let20!p))
(define-fun let22!p () (Poly Int) (PConst fresh_pf4_shift_bit4))
(define-fun let203!p () (Poly Int) (PMul let22!p let22!p))
(define-fun let182!p () (Poly Int) (PConst fresh_pf5_shift_bit5))
(define-fun let201!p () (Poly Int) (PMul let182!p let182!p))
(define-fun let180!p () (Poly Int) (PConst fresh_pf6_shift_bit6))
(define-fun let199!p () (Poly Int) (PMul let180!p let180!p))
(define-fun let178!p () (Poly Int) (PConst fresh_pf7_shift_bit7))
(define-fun let197!p () (Poly Int) (PMul let178!p let178!p))
(define-fun let176!p () (Poly Int) (PConst fresh_pf8_shift_bit8))
(define-fun let195!p () (Poly Int) (PMul let176!p let176!p))
(define-fun let174!p () (Poly Int) (PConst fresh_pf9_shift_bit9))
(define-fun let193!p () (Poly Int) (PMul let174!p let174!p))
(define-fun let172!p () (Poly Int) (PConst fresh_pf10_shift_bit10))
(define-fun let191!p () (Poly Int) (PMul let172!p let172!p))
(define-fun let170!p () (Poly Int) (PConst fresh_pf11_shift_bit11))
(define-fun let189!p () (Poly Int) (PMul let170!p let170!p))
(define-fun let9!p () (Poly Int) (PConst 2))
(define-fun let186!p () (Poly Int) (PMul let16!p let9!p))
(define-fun let6!p () (Poly Int) (PConst 4))
(define-fun let19!p () (Poly Int) (PMul let18!p let6!p))
(define-fun let3!p () (Poly Int) (PConst 8))
(define-fun let185!p () (Poly Int) (PMul let20!p let3!p))
(define-fun let0!p () (Poly Int) (PConst 16))
(define-fun let184!p () (Poly Int) (PMul let22!p let0!p))
(define-fun let107!p () (Poly Int) (PConst 32))
(define-fun let183!p () (Poly Int) (PMul let182!p let107!p))
(define-fun let104!p () (Poly Int) (PConst 64))
(define-fun let181!p () (Poly Int) (PMul let180!p let104!p))
(define-fun let101!p () (Poly Int) (PConst 128))
(define-fun let179!p () (Poly Int) (PMul let178!p let101!p))
(define-fun let98!p () (Poly Int) (PConst 256))
(define-fun let177!p () (Poly Int) (PMul let176!p let98!p))
(define-fun let95!p () (Poly Int) (PConst 512))
(define-fun let175!p () (Poly Int) (PMul let174!p let95!p))
(define-fun let92!p () (Poly Int) (PConst 1024))
(define-fun let173!p () (Poly Int) (PMul let172!p let92!p))
(define-fun let89!p () (Poly Int) (PConst 2048))
(define-fun let171!p () (Poly Int) (PMul let170!p let89!p))
(define-fun let187!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let14!p let186!p) let19!p) let185!p) let184!p) let183!p) let181!p) let179!p) let177!p) let175!p) let173!p) let171!p))
(define-fun let29!p () (Poly Int) (PConst b_def_1_bit3))
(define-fun let163!p () (Poly Int) (PNeg let29!p))
(define-fun let79!p () (Poly Int) (PConst 1))
(define-fun let164!p () (Poly Int) (PAdd let163!p let79!p))
(define-fun let26!p () (Poly Int) (PConst b_def_1_bit4))
(define-fun let161!p () (Poly Int) (PNeg let26!p))
(define-fun let162!p () (Poly Int) (PAdd let161!p let79!p))
(define-fun let165!p () (Poly Int) (PMul let164!p let162!p))
(define-fun let166!p () (Poly Int) (PNeg let165!p))
(define-fun let167!p () (Poly Int) (PAdd let166!p let79!p))
(define-fun let32!p () (Poly Int) (PConst b_def_1_bit2))
(define-fun let35!p () (Poly Int) (PConst b_def_1_bit1))
(define-fun let38!p () (Poly Int) (PConst b_def_1_bit0))
(define-fun let42!p () (Poly Int) (PConst a_def_1_bit4))
(define-fun let45!p () (Poly Int) (PConst a_def_1_bit3))
(define-fun let143!p () (Poly Int) (PMul let45!p let9!p))
(define-fun let48!p () (Poly Int) (PConst a_def_1_bit2))
(define-fun let142!p () (Poly Int) (PMul let48!p let6!p))
(define-fun let51!p () (Poly Int) (PConst a_def_1_bit1))
(define-fun let141!p () (Poly Int) (PMul let51!p let3!p))
(define-fun let54!p () (Poly Int) (PConst a_def_1_bit0))
(define-fun let140!p () (Poly Int) (PMul let54!p let0!p))
(define-fun let144!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let42!p let143!p) let142!p) let141!p) let140!p))
(define-fun let146!p () (Poly Int) (PMul let144!p let9!p))
(define-fun let145!p () (Poly Int) (PNeg let144!p))
(define-fun let147!p () (Poly Int) (PAdd let146!p let145!p))
(define-fun let148!p () (Poly Int) (PMul let38!p let147!p))
(define-fun let149!p () (Poly Int) (PAdd let148!p let144!p))
(define-fun let151!p () (Poly Int) (PMul let149!p let6!p))
(define-fun let150!p () (Poly Int) (PNeg let149!p))
(define-fun let152!p () (Poly Int) (PAdd let151!p let150!p))
(define-fun let153!p () (Poly Int) (PMul let35!p let152!p))
(define-fun let154!p () (Poly Int) (PAdd let153!p let149!p))
(define-fun let156!p () (Poly Int) (PMul let154!p let0!p))
(define-fun let155!p () (Poly Int) (PNeg let154!p))
(define-fun let157!p () (Poly Int) (PAdd let156!p let155!p))
(define-fun let158!p () (Poly Int) (PMul let32!p let157!p))
(define-fun let159!p () (Poly Int) (PAdd let158!p let154!p))
(define-fun let160!p () (Poly Int) (PNeg let159!p))
(define-fun let168!p () (Poly Int) (PMul let167!p let160!p))
(define-fun let169!p () (Poly Int) (PAdd let168!p let159!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf12_shift_bit0))
(define-fun let137!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let4!p () (Poly Int) (PConst fresh_pf13_shift_bit1))
(define-fun let135!p () (Poly Int) (PMul let4!p let4!p))
(define-fun let7!p () (Poly Int) (PConst fresh_pf14_shift_bit2))
(define-fun let133!p () (Poly Int) (PMul let7!p let7!p))
(define-fun let10!p () (Poly Int) (PConst fresh_pf15_shift_bit3))
(define-fun let131!p () (Poly Int) (PMul let10!p let10!p))
(define-fun let12!p () (Poly Int) (PConst fresh_pf16_shift_bit4))
(define-fun let129!p () (Poly Int) (PMul let12!p let12!p))
(define-fun let108!p () (Poly Int) (PConst fresh_pf17_shift_bit5))
(define-fun let127!p () (Poly Int) (PMul let108!p let108!p))
(define-fun let105!p () (Poly Int) (PConst fresh_pf18_shift_bit6))
(define-fun let125!p () (Poly Int) (PMul let105!p let105!p))
(define-fun let102!p () (Poly Int) (PConst fresh_pf19_shift_bit7))
(define-fun let123!p () (Poly Int) (PMul let102!p let102!p))
(define-fun let99!p () (Poly Int) (PConst fresh_pf20_shift_bit8))
(define-fun let121!p () (Poly Int) (PMul let99!p let99!p))
(define-fun let96!p () (Poly Int) (PConst fresh_pf21_shift_bit9))
(define-fun let119!p () (Poly Int) (PMul let96!p let96!p))
(define-fun let93!p () (Poly Int) (PConst fresh_pf22_shift_bit10))
(define-fun let117!p () (Poly Int) (PMul let93!p let93!p))
(define-fun let90!p () (Poly Int) (PConst fresh_pf23_shift_bit11))
(define-fun let115!p () (Poly Int) (PMul let90!p let90!p))
(define-fun let112!p () (Poly Int) (PMul let4!p let9!p))
(define-fun let8!p () (Poly Int) (PMul let7!p let6!p))
(define-fun let111!p () (Poly Int) (PMul let10!p let3!p))
(define-fun let110!p () (Poly Int) (PMul let12!p let0!p))
(define-fun let109!p () (Poly Int) (PMul let108!p let107!p))
(define-fun let106!p () (Poly Int) (PMul let105!p let104!p))
(define-fun let103!p () (Poly Int) (PMul let102!p let101!p))
(define-fun let100!p () (Poly Int) (PMul let99!p let98!p))
(define-fun let97!p () (Poly Int) (PMul let96!p let95!p))
(define-fun let94!p () (Poly Int) (PMul let93!p let92!p))
(define-fun let91!p () (Poly Int) (PMul let90!p let89!p))
(define-fun let113!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let1!p let112!p) let8!p) let111!p) let110!p) let109!p) let106!p) let103!p) let100!p) let97!p) let94!p) let91!p))
(define-fun let28!p () (Poly Int) (PConst b_def_2_bit3))
(define-fun let82!p () (Poly Int) (PNeg let28!p))
(define-fun let83!p () (Poly Int) (PAdd let82!p let79!p))
(define-fun let25!p () (Poly Int) (PConst b_def_2_bit4))
(define-fun let80!p () (Poly Int) (PNeg let25!p))
(define-fun let81!p () (Poly Int) (PAdd let80!p let79!p))
(define-fun let84!p () (Poly Int) (PMul let83!p let81!p))
(define-fun let85!p () (Poly Int) (PNeg let84!p))
(define-fun let86!p () (Poly Int) (PAdd let85!p let79!p))
(define-fun let31!p () (Poly Int) (PConst b_def_2_bit2))
(define-fun let34!p () (Poly Int) (PConst b_def_2_bit1))
(define-fun let37!p () (Poly Int) (PConst b_def_2_bit0))
(define-fun let41!p () (Poly Int) (PConst a_def_2_bit4))
(define-fun let44!p () (Poly Int) (PConst a_def_2_bit3))
(define-fun let61!p () (Poly Int) (PMul let44!p let9!p))
(define-fun let47!p () (Poly Int) (PConst a_def_2_bit2))
(define-fun let60!p () (Poly Int) (PMul let47!p let6!p))
(define-fun let50!p () (Poly Int) (PConst a_def_2_bit1))
(define-fun let59!p () (Poly Int) (PMul let50!p let3!p))
(define-fun let53!p () (Poly Int) (PConst a_def_2_bit0))
(define-fun let58!p () (Poly Int) (PMul let53!p let0!p))
(define-fun let62!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let41!p let61!p) let60!p) let59!p) let58!p))
(define-fun let64!p () (Poly Int) (PMul let62!p let9!p))
(define-fun let63!p () (Poly Int) (PNeg let62!p))
(define-fun let65!p () (Poly Int) (PAdd let64!p let63!p))
(define-fun let66!p () (Poly Int) (PMul let37!p let65!p))
(define-fun let67!p () (Poly Int) (PAdd let66!p let62!p))
(define-fun let69!p () (Poly Int) (PMul let67!p let6!p))
(define-fun let68!p () (Poly Int) (PNeg let67!p))
(define-fun let70!p () (Poly Int) (PAdd let69!p let68!p))
(define-fun let71!p () (Poly Int) (PMul let34!p let70!p))
(define-fun let72!p () (Poly Int) (PAdd let71!p let67!p))
(define-fun let74!p () (Poly Int) (PMul let72!p let0!p))
(define-fun let73!p () (Poly Int) (PNeg let72!p))
(define-fun let75!p () (Poly Int) (PAdd let74!p let73!p))
(define-fun let76!p () (Poly Int) (PMul let31!p let75!p))
(define-fun let77!p () (Poly Int) (PAdd let76!p let72!p))
(define-fun let78!p () (Poly Int) (PNeg let77!p))
(define-fun let87!p () (Poly Int) (PMul let86!p let78!p))
(define-fun let88!p () (Poly Int) (PAdd let87!p let77!p))
(define-fun let21!p () (Poly Int) (PMul let20!p let9!p))
(define-fun let17!p () (Poly Int) (PMul let16!p let3!p))
(define-fun let15!p () (Poly Int) (PMul let14!p let0!p))
(define-fun let23!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let22!p let21!p) let19!p) let17!p) let15!p))
(define-fun let11!p () (Poly Int) (PMul let10!p let9!p))
(define-fun let5!p () (Poly Int) (PMul let4!p let3!p))
(define-fun let2!p () (Poly Int) (PMul let1!p let0!p))
(define-fun let13!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let12!p let11!p) let8!p) let5!p) let2!p))
; native part
(assert (>= fresh_pf12_shift_bit0 0)) ; native 0
(assert (< fresh_pf12_shift_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf13_shift_bit1 0)) ; native 2
(assert (< fresh_pf13_shift_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf14_shift_bit2 0)) ; native 4
(assert (< fresh_pf14_shift_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf15_shift_bit3 0)) ; native 6
(assert (< fresh_pf15_shift_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf16_shift_bit4 0)) ; native 8
(assert (< fresh_pf16_shift_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf0_shift_bit0 0)) ; native 10
(assert (< fresh_pf0_shift_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf1_shift_bit1 0)) ; native 12
(assert (< fresh_pf1_shift_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf2_shift_bit2 0)) ; native 14
(assert (< fresh_pf2_shift_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf3_shift_bit3 0)) ; native 16
(assert (< fresh_pf3_shift_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf4_shift_bit4 0)) ; native 18
(assert (< fresh_pf4_shift_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= b_def_2_bit4 0)) ; native 20
(assert (< b_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= b_def_1_bit4 0)) ; native 22
(assert (< b_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= b_def_2_bit3 0)) ; native 24
(assert (< b_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= b_def_1_bit3 0)) ; native 26
(assert (< b_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= b_def_2_bit2 0)) ; native 28
(assert (< b_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= b_def_1_bit2 0)) ; native 30
(assert (< b_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= b_def_2_bit1 0)) ; native 32
(assert (< b_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= b_def_1_bit1 0)) ; native 34
(assert (< b_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= b_def_2_bit0 0)) ; native 36
(assert (< b_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= b_def_1_bit0 0)) ; native 38
(assert (< b_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= a_def_2_bit4 0)) ; native 40
(assert (< a_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= a_def_1_bit4 0)) ; native 42
(assert (< a_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= a_def_2_bit3 0)) ; native 44
(assert (< a_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= a_def_1_bit3 0)) ; native 46
(assert (< a_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= a_def_2_bit2 0)) ; native 48
(assert (< a_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= a_def_1_bit2 0)) ; native 50
(assert (< a_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= a_def_2_bit1 0)) ; native 52
(assert (< a_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= a_def_1_bit1 0)) ; native 54
(assert (< a_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= a_def_2_bit0 0)) ; native 56
(assert (< a_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= a_def_1_bit0 0)) ; native 58
(assert (< a_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= fresh_pf23_shift_bit11 0)) ; native 60
(assert (< fresh_pf23_shift_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= fresh_pf22_shift_bit10 0)) ; native 62
(assert (< fresh_pf22_shift_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= fresh_pf21_shift_bit9 0)) ; native 64
(assert (< fresh_pf21_shift_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= fresh_pf20_shift_bit8 0)) ; native 66
(assert (< fresh_pf20_shift_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= fresh_pf19_shift_bit7 0)) ; native 68
(assert (< fresh_pf19_shift_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= fresh_pf18_shift_bit6 0)) ; native 70
(assert (< fresh_pf18_shift_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= fresh_pf17_shift_bit5 0)) ; native 72
(assert (< fresh_pf17_shift_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= fresh_pf11_shift_bit11 0)) ; native 74
(assert (< fresh_pf11_shift_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert (>= fresh_pf10_shift_bit10 0)) ; native 76
(assert (< fresh_pf10_shift_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 77
(assert (>= fresh_pf9_shift_bit9 0)) ; native 78
(assert (< fresh_pf9_shift_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 79
(assert (>= fresh_pf8_shift_bit8 0)) ; native 80
(assert (< fresh_pf8_shift_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 81
(assert (>= fresh_pf7_shift_bit7 0)) ; native 82
(assert (< fresh_pf7_shift_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 83
(assert (>= fresh_pf6_shift_bit6 0)) ; native 84
(assert (< fresh_pf6_shift_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 85
(assert (>= fresh_pf5_shift_bit5 0)) ; native 86
(assert (< fresh_pf5_shift_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 87
(assert let212) ; native 88
(assert let210) ; native 89
(assert let208) ; native 90
(assert let206) ; native 91
(assert let204) ; native 92
(assert let202) ; native 93
(assert let200) ; native 94
(assert let198) ; native 95
(assert let196) ; native 96
(assert let194) ; native 97
(assert let192) ; native 98
(assert let190) ; native 99
(assert let188) ; native 100
(assert let138) ; native 101
(assert let136) ; native 102
(assert let134) ; native 103
(assert let132) ; native 104
(assert let130) ; native 105
(assert let128) ; native 106
(assert let126) ; native 107
(assert let124) ; native 108
(assert let122) ; native 109
(assert let120) ; native 110
(assert let118) ; native 111
(assert let116) ; native 112
(assert let114) ; native 113
(assert let55) ; native 114
(assert let52) ; native 115
(assert let49) ; native 116
(assert let46) ; native 117
(assert let43) ; native 118
(assert let39) ; native 119
(assert let36) ; native 120
(assert let33) ; native 121
(assert let30) ; native 122
(assert let27) ; native 123
(assert (not let24)) ; native 124
; algebraic part
(assert (eqmodP1 let211!p let14!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 88
(assert (eqmodP1 let209!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 89
(assert (eqmodP1 let207!p let18!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 90
(assert (eqmodP1 let205!p let20!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 91
(assert (eqmodP1 let203!p let22!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 92
(assert (eqmodP1 let201!p let182!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 93
(assert (eqmodP1 let199!p let180!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 94
(assert (eqmodP1 let197!p let178!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 95
(assert (eqmodP1 let195!p let176!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 96
(assert (eqmodP1 let193!p let174!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 97
(assert (eqmodP1 let191!p let172!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 98
(assert (eqmodP1 let189!p let170!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 99
(assert (eqmodP1 let187!p let169!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 100
(assert (eqmodP1 let137!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 101
(assert (eqmodP1 let135!p let4!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 102
(assert (eqmodP1 let133!p let7!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 103
(assert (eqmodP1 let131!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 104
(assert (eqmodP1 let129!p let12!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 105
(assert (eqmodP1 let127!p let108!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 106
(assert (eqmodP1 let125!p let105!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 107
(assert (eqmodP1 let123!p let102!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 108
(assert (eqmodP1 let121!p let99!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 109
(assert (eqmodP1 let119!p let96!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 110
(assert (eqmodP1 let117!p let93!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 111
(assert (eqmodP1 let115!p let90!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 112
(assert (eqmodP1 let113!p let88!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 113
(assert (eqmodP1 let54!p let53!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 114
(assert (eqmodP1 let51!p let50!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 115
(assert (eqmodP1 let48!p let47!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 116
(assert (eqmodP1 let45!p let44!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 117
(assert (eqmodP1 let42!p let41!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 118
(assert (eqmodP1 let38!p let37!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 119
(assert (eqmodP1 let35!p let34!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 120
(assert (eqmodP1 let32!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 121
(assert (eqmodP1 let29!p let28!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 122
(assert (eqmodP1 let26!p let25!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 123
(assert (not (eqmodP1 let23!p let13!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 124
(check-sat)
(exit)
