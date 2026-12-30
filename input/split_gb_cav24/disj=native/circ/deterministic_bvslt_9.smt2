; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvslt_9.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 40/40/40/40 disj 0/0/0/0 neg 1/1/1/1 other 112/0/112/0; selectors 0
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
(declare-fun fresh_pf19_cmp_bit9 () Int)
(declare-fun fresh_pf9_cmp_bit9 () Int)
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
(declare-fun fresh_pf18_cmp_bit8 () Int)
(declare-fun fresh_pf17_cmp_bit7 () Int)
(declare-fun fresh_pf16_cmp_bit6 () Int)
(declare-fun fresh_pf15_cmp_bit5 () Int)
(declare-fun fresh_pf14_cmp_bit4 () Int)
(declare-fun fresh_pf13_cmp_bit3 () Int)
(declare-fun fresh_pf12_cmp_bit2 () Int)
(declare-fun fresh_pf11_cmp_bit1 () Int)
(declare-fun fresh_pf10_cmp_bit0 () Int)
(declare-fun fresh_pf8_cmp_bit8 () Int)
(declare-fun fresh_pf7_cmp_bit7 () Int)
(declare-fun fresh_pf6_cmp_bit6 () Int)
(declare-fun fresh_pf5_cmp_bit5 () Int)
(declare-fun fresh_pf4_cmp_bit4 () Int)
(declare-fun fresh_pf3_cmp_bit3 () Int)
(declare-fun fresh_pf2_cmp_bit2 () Int)
(declare-fun fresh_pf1_cmp_bit1 () Int)
(declare-fun fresh_pf0_cmp_bit0 () Int)
(define-fun let0 () Int fresh_pf19_cmp_bit9)
(define-fun let1 () Int fresh_pf9_cmp_bit9)
(define-fun let2 () Bool (= (mod (- let1 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let3 () Int b_def_2_bit8)
(define-fun let4 () Int b_def_1_bit8)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Int b_def_2_bit7)
(define-fun let7 () Int b_def_1_bit7)
(define-fun let8 () Bool (= (mod (- let7 let6) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Int b_def_2_bit6)
(define-fun let10 () Int b_def_1_bit6)
(define-fun let11 () Bool (= (mod (- let10 let9) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let12 () Int b_def_2_bit5)
(define-fun let13 () Int b_def_1_bit5)
(define-fun let14 () Bool (= (mod (- let13 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let15 () Int b_def_2_bit4)
(define-fun let16 () Int b_def_1_bit4)
(define-fun let17 () Bool (= (mod (- let16 let15) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let18 () Int b_def_2_bit3)
(define-fun let19 () Int b_def_1_bit3)
(define-fun let20 () Bool (= (mod (- let19 let18) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int b_def_2_bit2)
(define-fun let22 () Int b_def_1_bit2)
(define-fun let23 () Bool (= (mod (- let22 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let24 () Int b_def_2_bit1)
(define-fun let25 () Int b_def_1_bit1)
(define-fun let26 () Bool (= (mod (- let25 let24) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let27 () Int b_def_2_bit0)
(define-fun let28 () Int b_def_1_bit0)
(define-fun let29 () Bool (= (mod (- let28 let27) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let30 () Bool (and let29 let26 let23 let20 let17 let14 let11 let8 let5))
(define-fun let31 () Int a_def_2_bit8)
(define-fun let32 () Int a_def_1_bit8)
(define-fun let33 () Bool (= (mod (- let32 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let34 () Int a_def_2_bit7)
(define-fun let35 () Int a_def_1_bit7)
(define-fun let36 () Bool (= (mod (- let35 let34) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let37 () Int a_def_2_bit6)
(define-fun let38 () Int a_def_1_bit6)
(define-fun let39 () Bool (= (mod (- let38 let37) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let40 () Int a_def_2_bit5)
(define-fun let41 () Int a_def_1_bit5)
(define-fun let42 () Bool (= (mod (- let41 let40) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let43 () Int a_def_2_bit4)
(define-fun let44 () Int a_def_1_bit4)
(define-fun let45 () Bool (= (mod (- let44 let43) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Int a_def_2_bit3)
(define-fun let47 () Int a_def_1_bit3)
(define-fun let48 () Bool (= (mod (- let47 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let49 () Int a_def_2_bit2)
(define-fun let50 () Int a_def_1_bit2)
(define-fun let51 () Bool (= (mod (- let50 let49) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let52 () Int a_def_2_bit1)
(define-fun let53 () Int a_def_1_bit1)
(define-fun let54 () Bool (= (mod (- let53 let52) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let55 () Int a_def_2_bit0)
(define-fun let56 () Int a_def_1_bit0)
(define-fun let57 () Bool (= (mod (- let56 let55) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let58 () Bool (and let57 let54 let51 let48 let45 let42 let39 let36 let33))
(define-fun let59 () Bool (and let58 let30))
(define-fun let60 () Int 511)
(define-fun let61 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184257)
(define-fun let62 () Int (* let31 let61))
(define-fun let63 () Int 128)
(define-fun let64 () Int (* let34 let63))
(define-fun let65 () Int 64)
(define-fun let66 () Int (* let37 let65))
(define-fun let67 () Int 32)
(define-fun let68 () Int (* let40 let67))
(define-fun let69 () Int 16)
(define-fun let70 () Int (* let43 let69))
(define-fun let71 () Int 8)
(define-fun let72 () Int (* let46 let71))
(define-fun let73 () Int 4)
(define-fun let74 () Int (* let49 let73))
(define-fun let75 () Int 2)
(define-fun let76 () Int (* let52 let75))
(define-fun let77 () Int (+ let55 let76 let74 let72 let70 let68 let66 let64 let62))
(define-fun let78 () Int (- let77))
(define-fun let79 () Int (* let3 let61))
(define-fun let80 () Int (* let6 let63))
(define-fun let81 () Int (* let9 let65))
(define-fun let82 () Int (* let12 let67))
(define-fun let83 () Int (* let15 let69))
(define-fun let84 () Int (* let18 let71))
(define-fun let85 () Int (* let21 let73))
(define-fun let86 () Int (* let24 let75))
(define-fun let87 () Int (+ let27 let86 let85 let84 let83 let82 let81 let80 let79))
(define-fun let88 () Int (+ let87 let78 let60))
(define-fun let89 () Int 512)
(define-fun let90 () Int (* let0 let89))
(define-fun let91 () Int 256)
(define-fun let92 () Int fresh_pf18_cmp_bit8)
(define-fun let93 () Int (* let92 let91))
(define-fun let94 () Int fresh_pf17_cmp_bit7)
(define-fun let95 () Int (* let94 let63))
(define-fun let96 () Int fresh_pf16_cmp_bit6)
(define-fun let97 () Int (* let96 let65))
(define-fun let98 () Int fresh_pf15_cmp_bit5)
(define-fun let99 () Int (* let98 let67))
(define-fun let100 () Int fresh_pf14_cmp_bit4)
(define-fun let101 () Int (* let100 let69))
(define-fun let102 () Int fresh_pf13_cmp_bit3)
(define-fun let103 () Int (* let102 let71))
(define-fun let104 () Int fresh_pf12_cmp_bit2)
(define-fun let105 () Int (* let104 let73))
(define-fun let106 () Int fresh_pf11_cmp_bit1)
(define-fun let107 () Int (* let106 let75))
(define-fun let108 () Int fresh_pf10_cmp_bit0)
(define-fun let109 () Int (+ let108 let107 let105 let103 let101 let99 let97 let95 let93 let90))
(define-fun let110 () Bool (= (mod (- let109 let88) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let111 () Int (* let0 let0))
(define-fun let112 () Bool (= (mod (- let111 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let113 () Int (* let92 let92))
(define-fun let114 () Bool (= (mod (- let113 let92) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let115 () Int (* let94 let94))
(define-fun let116 () Bool (= (mod (- let115 let94) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let117 () Int (* let96 let96))
(define-fun let118 () Bool (= (mod (- let117 let96) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let119 () Int (* let98 let98))
(define-fun let120 () Bool (= (mod (- let119 let98) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let121 () Int (* let100 let100))
(define-fun let122 () Bool (= (mod (- let121 let100) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let123 () Int (* let102 let102))
(define-fun let124 () Bool (= (mod (- let123 let102) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let125 () Int (* let104 let104))
(define-fun let126 () Bool (= (mod (- let125 let104) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let127 () Int (* let106 let106))
(define-fun let128 () Bool (= (mod (- let127 let106) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let129 () Int (* let108 let108))
(define-fun let130 () Bool (= (mod (- let129 let108) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let131 () Bool (and let130 let128 let126 let124 let122 let120 let118 let116 let114 let112 let110))
(define-fun let132 () Int (* let32 let61))
(define-fun let133 () Int (* let35 let63))
(define-fun let134 () Int (* let38 let65))
(define-fun let135 () Int (* let41 let67))
(define-fun let136 () Int (* let44 let69))
(define-fun let137 () Int (* let47 let71))
(define-fun let138 () Int (* let50 let73))
(define-fun let139 () Int (* let53 let75))
(define-fun let140 () Int (+ let56 let139 let138 let137 let136 let135 let134 let133 let132))
(define-fun let141 () Int (- let140))
(define-fun let142 () Int (* let4 let61))
(define-fun let143 () Int (* let7 let63))
(define-fun let144 () Int (* let10 let65))
(define-fun let145 () Int (* let13 let67))
(define-fun let146 () Int (* let16 let69))
(define-fun let147 () Int (* let19 let71))
(define-fun let148 () Int (* let22 let73))
(define-fun let149 () Int (* let25 let75))
(define-fun let150 () Int (+ let28 let149 let148 let147 let146 let145 let144 let143 let142))
(define-fun let151 () Int (+ let150 let141 let60))
(define-fun let152 () Int (* let1 let89))
(define-fun let153 () Int fresh_pf8_cmp_bit8)
(define-fun let154 () Int (* let153 let91))
(define-fun let155 () Int fresh_pf7_cmp_bit7)
(define-fun let156 () Int (* let155 let63))
(define-fun let157 () Int fresh_pf6_cmp_bit6)
(define-fun let158 () Int (* let157 let65))
(define-fun let159 () Int fresh_pf5_cmp_bit5)
(define-fun let160 () Int (* let159 let67))
(define-fun let161 () Int fresh_pf4_cmp_bit4)
(define-fun let162 () Int (* let161 let69))
(define-fun let163 () Int fresh_pf3_cmp_bit3)
(define-fun let164 () Int (* let163 let71))
(define-fun let165 () Int fresh_pf2_cmp_bit2)
(define-fun let166 () Int (* let165 let73))
(define-fun let167 () Int fresh_pf1_cmp_bit1)
(define-fun let168 () Int (* let167 let75))
(define-fun let169 () Int fresh_pf0_cmp_bit0)
(define-fun let170 () Int (+ let169 let168 let166 let164 let162 let160 let158 let156 let154 let152))
(define-fun let171 () Bool (= (mod (- let170 let151) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let172 () Int (* let1 let1))
(define-fun let173 () Bool (= (mod (- let172 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let174 () Int (* let153 let153))
(define-fun let175 () Bool (= (mod (- let174 let153) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let176 () Int (* let155 let155))
(define-fun let177 () Bool (= (mod (- let176 let155) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let178 () Int (* let157 let157))
(define-fun let179 () Bool (= (mod (- let178 let157) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let180 () Int (* let159 let159))
(define-fun let181 () Bool (= (mod (- let180 let159) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let182 () Int (* let161 let161))
(define-fun let183 () Bool (= (mod (- let182 let161) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let184 () Int (* let163 let163))
(define-fun let185 () Bool (= (mod (- let184 let163) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let186 () Int (* let165 let165))
(define-fun let187 () Bool (= (mod (- let186 let165) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let188 () Int (* let167 let167))
(define-fun let189 () Bool (= (mod (- let188 let167) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let190 () Int (* let169 let169))
(define-fun let191 () Bool (= (mod (- let190 let169) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let192 () Bool (and let191 let189 let187 let185 let183 let181 let179 let177 let175 let173 let171))
(define-fun let193 () Bool (and let192 let131 let59))
(define-fun let194 () Bool (=> let193 let2))
(define-fun let195 () Bool (not let194))
(define-fun let169!p () (Poly Int) (PConst fresh_pf0_cmp_bit0))
(define-fun let190!p () (Poly Int) (PMul let169!p let169!p))
(define-fun let167!p () (Poly Int) (PConst fresh_pf1_cmp_bit1))
(define-fun let188!p () (Poly Int) (PMul let167!p let167!p))
(define-fun let165!p () (Poly Int) (PConst fresh_pf2_cmp_bit2))
(define-fun let186!p () (Poly Int) (PMul let165!p let165!p))
(define-fun let163!p () (Poly Int) (PConst fresh_pf3_cmp_bit3))
(define-fun let184!p () (Poly Int) (PMul let163!p let163!p))
(define-fun let161!p () (Poly Int) (PConst fresh_pf4_cmp_bit4))
(define-fun let182!p () (Poly Int) (PMul let161!p let161!p))
(define-fun let159!p () (Poly Int) (PConst fresh_pf5_cmp_bit5))
(define-fun let180!p () (Poly Int) (PMul let159!p let159!p))
(define-fun let157!p () (Poly Int) (PConst fresh_pf6_cmp_bit6))
(define-fun let178!p () (Poly Int) (PMul let157!p let157!p))
(define-fun let155!p () (Poly Int) (PConst fresh_pf7_cmp_bit7))
(define-fun let176!p () (Poly Int) (PMul let155!p let155!p))
(define-fun let153!p () (Poly Int) (PConst fresh_pf8_cmp_bit8))
(define-fun let174!p () (Poly Int) (PMul let153!p let153!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf9_cmp_bit9))
(define-fun let172!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let75!p () (Poly Int) (PConst 2))
(define-fun let168!p () (Poly Int) (PMul let167!p let75!p))
(define-fun let73!p () (Poly Int) (PConst 4))
(define-fun let166!p () (Poly Int) (PMul let165!p let73!p))
(define-fun let71!p () (Poly Int) (PConst 8))
(define-fun let164!p () (Poly Int) (PMul let163!p let71!p))
(define-fun let69!p () (Poly Int) (PConst 16))
(define-fun let162!p () (Poly Int) (PMul let161!p let69!p))
(define-fun let67!p () (Poly Int) (PConst 32))
(define-fun let160!p () (Poly Int) (PMul let159!p let67!p))
(define-fun let65!p () (Poly Int) (PConst 64))
(define-fun let158!p () (Poly Int) (PMul let157!p let65!p))
(define-fun let63!p () (Poly Int) (PConst 128))
(define-fun let156!p () (Poly Int) (PMul let155!p let63!p))
(define-fun let91!p () (Poly Int) (PConst 256))
(define-fun let154!p () (Poly Int) (PMul let153!p let91!p))
(define-fun let89!p () (Poly Int) (PConst 512))
(define-fun let152!p () (Poly Int) (PMul let1!p let89!p))
(define-fun let170!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let169!p let168!p) let166!p) let164!p) let162!p) let160!p) let158!p) let156!p) let154!p) let152!p))
(define-fun let28!p () (Poly Int) (PConst b_def_1_bit0))
(define-fun let25!p () (Poly Int) (PConst b_def_1_bit1))
(define-fun let149!p () (Poly Int) (PMul let25!p let75!p))
(define-fun let22!p () (Poly Int) (PConst b_def_1_bit2))
(define-fun let148!p () (Poly Int) (PMul let22!p let73!p))
(define-fun let19!p () (Poly Int) (PConst b_def_1_bit3))
(define-fun let147!p () (Poly Int) (PMul let19!p let71!p))
(define-fun let16!p () (Poly Int) (PConst b_def_1_bit4))
(define-fun let146!p () (Poly Int) (PMul let16!p let69!p))
(define-fun let13!p () (Poly Int) (PConst b_def_1_bit5))
(define-fun let145!p () (Poly Int) (PMul let13!p let67!p))
(define-fun let10!p () (Poly Int) (PConst b_def_1_bit6))
(define-fun let144!p () (Poly Int) (PMul let10!p let65!p))
(define-fun let7!p () (Poly Int) (PConst b_def_1_bit7))
(define-fun let143!p () (Poly Int) (PMul let7!p let63!p))
(define-fun let4!p () (Poly Int) (PConst b_def_1_bit8))
(define-fun let61!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184257))
(define-fun let142!p () (Poly Int) (PMul let4!p let61!p))
(define-fun let150!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let28!p let149!p) let148!p) let147!p) let146!p) let145!p) let144!p) let143!p) let142!p))
(define-fun let56!p () (Poly Int) (PConst a_def_1_bit0))
(define-fun let53!p () (Poly Int) (PConst a_def_1_bit1))
(define-fun let139!p () (Poly Int) (PMul let53!p let75!p))
(define-fun let50!p () (Poly Int) (PConst a_def_1_bit2))
(define-fun let138!p () (Poly Int) (PMul let50!p let73!p))
(define-fun let47!p () (Poly Int) (PConst a_def_1_bit3))
(define-fun let137!p () (Poly Int) (PMul let47!p let71!p))
(define-fun let44!p () (Poly Int) (PConst a_def_1_bit4))
(define-fun let136!p () (Poly Int) (PMul let44!p let69!p))
(define-fun let41!p () (Poly Int) (PConst a_def_1_bit5))
(define-fun let135!p () (Poly Int) (PMul let41!p let67!p))
(define-fun let38!p () (Poly Int) (PConst a_def_1_bit6))
(define-fun let134!p () (Poly Int) (PMul let38!p let65!p))
(define-fun let35!p () (Poly Int) (PConst a_def_1_bit7))
(define-fun let133!p () (Poly Int) (PMul let35!p let63!p))
(define-fun let32!p () (Poly Int) (PConst a_def_1_bit8))
(define-fun let132!p () (Poly Int) (PMul let32!p let61!p))
(define-fun let140!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let56!p let139!p) let138!p) let137!p) let136!p) let135!p) let134!p) let133!p) let132!p))
(define-fun let141!p () (Poly Int) (PNeg let140!p))
(define-fun let60!p () (Poly Int) (PConst 511))
(define-fun let151!p () (Poly Int) (PAdd (PAdd let150!p let141!p) let60!p))
(define-fun let108!p () (Poly Int) (PConst fresh_pf10_cmp_bit0))
(define-fun let129!p () (Poly Int) (PMul let108!p let108!p))
(define-fun let106!p () (Poly Int) (PConst fresh_pf11_cmp_bit1))
(define-fun let127!p () (Poly Int) (PMul let106!p let106!p))
(define-fun let104!p () (Poly Int) (PConst fresh_pf12_cmp_bit2))
(define-fun let125!p () (Poly Int) (PMul let104!p let104!p))
(define-fun let102!p () (Poly Int) (PConst fresh_pf13_cmp_bit3))
(define-fun let123!p () (Poly Int) (PMul let102!p let102!p))
(define-fun let100!p () (Poly Int) (PConst fresh_pf14_cmp_bit4))
(define-fun let121!p () (Poly Int) (PMul let100!p let100!p))
(define-fun let98!p () (Poly Int) (PConst fresh_pf15_cmp_bit5))
(define-fun let119!p () (Poly Int) (PMul let98!p let98!p))
(define-fun let96!p () (Poly Int) (PConst fresh_pf16_cmp_bit6))
(define-fun let117!p () (Poly Int) (PMul let96!p let96!p))
(define-fun let94!p () (Poly Int) (PConst fresh_pf17_cmp_bit7))
(define-fun let115!p () (Poly Int) (PMul let94!p let94!p))
(define-fun let92!p () (Poly Int) (PConst fresh_pf18_cmp_bit8))
(define-fun let113!p () (Poly Int) (PMul let92!p let92!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf19_cmp_bit9))
(define-fun let111!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let107!p () (Poly Int) (PMul let106!p let75!p))
(define-fun let105!p () (Poly Int) (PMul let104!p let73!p))
(define-fun let103!p () (Poly Int) (PMul let102!p let71!p))
(define-fun let101!p () (Poly Int) (PMul let100!p let69!p))
(define-fun let99!p () (Poly Int) (PMul let98!p let67!p))
(define-fun let97!p () (Poly Int) (PMul let96!p let65!p))
(define-fun let95!p () (Poly Int) (PMul let94!p let63!p))
(define-fun let93!p () (Poly Int) (PMul let92!p let91!p))
(define-fun let90!p () (Poly Int) (PMul let0!p let89!p))
(define-fun let109!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let108!p let107!p) let105!p) let103!p) let101!p) let99!p) let97!p) let95!p) let93!p) let90!p))
(define-fun let27!p () (Poly Int) (PConst b_def_2_bit0))
(define-fun let24!p () (Poly Int) (PConst b_def_2_bit1))
(define-fun let86!p () (Poly Int) (PMul let24!p let75!p))
(define-fun let21!p () (Poly Int) (PConst b_def_2_bit2))
(define-fun let85!p () (Poly Int) (PMul let21!p let73!p))
(define-fun let18!p () (Poly Int) (PConst b_def_2_bit3))
(define-fun let84!p () (Poly Int) (PMul let18!p let71!p))
(define-fun let15!p () (Poly Int) (PConst b_def_2_bit4))
(define-fun let83!p () (Poly Int) (PMul let15!p let69!p))
(define-fun let12!p () (Poly Int) (PConst b_def_2_bit5))
(define-fun let82!p () (Poly Int) (PMul let12!p let67!p))
(define-fun let9!p () (Poly Int) (PConst b_def_2_bit6))
(define-fun let81!p () (Poly Int) (PMul let9!p let65!p))
(define-fun let6!p () (Poly Int) (PConst b_def_2_bit7))
(define-fun let80!p () (Poly Int) (PMul let6!p let63!p))
(define-fun let3!p () (Poly Int) (PConst b_def_2_bit8))
(define-fun let79!p () (Poly Int) (PMul let3!p let61!p))
(define-fun let87!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let27!p let86!p) let85!p) let84!p) let83!p) let82!p) let81!p) let80!p) let79!p))
(define-fun let55!p () (Poly Int) (PConst a_def_2_bit0))
(define-fun let52!p () (Poly Int) (PConst a_def_2_bit1))
(define-fun let76!p () (Poly Int) (PMul let52!p let75!p))
(define-fun let49!p () (Poly Int) (PConst a_def_2_bit2))
(define-fun let74!p () (Poly Int) (PMul let49!p let73!p))
(define-fun let46!p () (Poly Int) (PConst a_def_2_bit3))
(define-fun let72!p () (Poly Int) (PMul let46!p let71!p))
(define-fun let43!p () (Poly Int) (PConst a_def_2_bit4))
(define-fun let70!p () (Poly Int) (PMul let43!p let69!p))
(define-fun let40!p () (Poly Int) (PConst a_def_2_bit5))
(define-fun let68!p () (Poly Int) (PMul let40!p let67!p))
(define-fun let37!p () (Poly Int) (PConst a_def_2_bit6))
(define-fun let66!p () (Poly Int) (PMul let37!p let65!p))
(define-fun let34!p () (Poly Int) (PConst a_def_2_bit7))
(define-fun let64!p () (Poly Int) (PMul let34!p let63!p))
(define-fun let31!p () (Poly Int) (PConst a_def_2_bit8))
(define-fun let62!p () (Poly Int) (PMul let31!p let61!p))
(define-fun let77!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let55!p let76!p) let74!p) let72!p) let70!p) let68!p) let66!p) let64!p) let62!p))
(define-fun let78!p () (Poly Int) (PNeg let77!p))
(define-fun let88!p () (Poly Int) (PAdd (PAdd let87!p let78!p) let60!p))
; native part
(assert (>= fresh_pf19_cmp_bit9 0)) ; native 0
(assert (< fresh_pf19_cmp_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf9_cmp_bit9 0)) ; native 2
(assert (< fresh_pf9_cmp_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= b_def_2_bit8 0)) ; native 4
(assert (< b_def_2_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= b_def_1_bit8 0)) ; native 6
(assert (< b_def_1_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= b_def_2_bit7 0)) ; native 8
(assert (< b_def_2_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= b_def_1_bit7 0)) ; native 10
(assert (< b_def_1_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= b_def_2_bit6 0)) ; native 12
(assert (< b_def_2_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= b_def_1_bit6 0)) ; native 14
(assert (< b_def_1_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= b_def_2_bit5 0)) ; native 16
(assert (< b_def_2_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= b_def_1_bit5 0)) ; native 18
(assert (< b_def_1_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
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
(assert (>= a_def_2_bit8 0)) ; native 40
(assert (< a_def_2_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= a_def_1_bit8 0)) ; native 42
(assert (< a_def_1_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= a_def_2_bit7 0)) ; native 44
(assert (< a_def_2_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= a_def_1_bit7 0)) ; native 46
(assert (< a_def_1_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= a_def_2_bit6 0)) ; native 48
(assert (< a_def_2_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= a_def_1_bit6 0)) ; native 50
(assert (< a_def_1_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= a_def_2_bit5 0)) ; native 52
(assert (< a_def_2_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= a_def_1_bit5 0)) ; native 54
(assert (< a_def_1_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= a_def_2_bit4 0)) ; native 56
(assert (< a_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= a_def_1_bit4 0)) ; native 58
(assert (< a_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= a_def_2_bit3 0)) ; native 60
(assert (< a_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= a_def_1_bit3 0)) ; native 62
(assert (< a_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= a_def_2_bit2 0)) ; native 64
(assert (< a_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= a_def_1_bit2 0)) ; native 66
(assert (< a_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= a_def_2_bit1 0)) ; native 68
(assert (< a_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= a_def_1_bit1 0)) ; native 70
(assert (< a_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= a_def_2_bit0 0)) ; native 72
(assert (< a_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= a_def_1_bit0 0)) ; native 74
(assert (< a_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert (>= fresh_pf18_cmp_bit8 0)) ; native 76
(assert (< fresh_pf18_cmp_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 77
(assert (>= fresh_pf17_cmp_bit7 0)) ; native 78
(assert (< fresh_pf17_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 79
(assert (>= fresh_pf16_cmp_bit6 0)) ; native 80
(assert (< fresh_pf16_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 81
(assert (>= fresh_pf15_cmp_bit5 0)) ; native 82
(assert (< fresh_pf15_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 83
(assert (>= fresh_pf14_cmp_bit4 0)) ; native 84
(assert (< fresh_pf14_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 85
(assert (>= fresh_pf13_cmp_bit3 0)) ; native 86
(assert (< fresh_pf13_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 87
(assert (>= fresh_pf12_cmp_bit2 0)) ; native 88
(assert (< fresh_pf12_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 89
(assert (>= fresh_pf11_cmp_bit1 0)) ; native 90
(assert (< fresh_pf11_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 91
(assert (>= fresh_pf10_cmp_bit0 0)) ; native 92
(assert (< fresh_pf10_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 93
(assert (>= fresh_pf8_cmp_bit8 0)) ; native 94
(assert (< fresh_pf8_cmp_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 95
(assert (>= fresh_pf7_cmp_bit7 0)) ; native 96
(assert (< fresh_pf7_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 97
(assert (>= fresh_pf6_cmp_bit6 0)) ; native 98
(assert (< fresh_pf6_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 99
(assert (>= fresh_pf5_cmp_bit5 0)) ; native 100
(assert (< fresh_pf5_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 101
(assert (>= fresh_pf4_cmp_bit4 0)) ; native 102
(assert (< fresh_pf4_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 103
(assert (>= fresh_pf3_cmp_bit3 0)) ; native 104
(assert (< fresh_pf3_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 105
(assert (>= fresh_pf2_cmp_bit2 0)) ; native 106
(assert (< fresh_pf2_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 107
(assert (>= fresh_pf1_cmp_bit1 0)) ; native 108
(assert (< fresh_pf1_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 109
(assert (>= fresh_pf0_cmp_bit0 0)) ; native 110
(assert (< fresh_pf0_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 111
(assert let191) ; native 112
(assert let189) ; native 113
(assert let187) ; native 114
(assert let185) ; native 115
(assert let183) ; native 116
(assert let181) ; native 117
(assert let179) ; native 118
(assert let177) ; native 119
(assert let175) ; native 120
(assert let173) ; native 121
(assert let171) ; native 122
(assert let130) ; native 123
(assert let128) ; native 124
(assert let126) ; native 125
(assert let124) ; native 126
(assert let122) ; native 127
(assert let120) ; native 128
(assert let118) ; native 129
(assert let116) ; native 130
(assert let114) ; native 131
(assert let112) ; native 132
(assert let110) ; native 133
(assert let57) ; native 134
(assert let54) ; native 135
(assert let51) ; native 136
(assert let48) ; native 137
(assert let45) ; native 138
(assert let42) ; native 139
(assert let39) ; native 140
(assert let36) ; native 141
(assert let33) ; native 142
(assert let29) ; native 143
(assert let26) ; native 144
(assert let23) ; native 145
(assert let20) ; native 146
(assert let17) ; native 147
(assert let14) ; native 148
(assert let11) ; native 149
(assert let8) ; native 150
(assert let5) ; native 151
(assert (not let2)) ; native 152
; algebraic part
(assert (eqmodP1 let190!p let169!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 112
(assert (eqmodP1 let188!p let167!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 113
(assert (eqmodP1 let186!p let165!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 114
(assert (eqmodP1 let184!p let163!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 115
(assert (eqmodP1 let182!p let161!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 116
(assert (eqmodP1 let180!p let159!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 117
(assert (eqmodP1 let178!p let157!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 118
(assert (eqmodP1 let176!p let155!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 119
(assert (eqmodP1 let174!p let153!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 120
(assert (eqmodP1 let172!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 121
(assert (eqmodP1 let170!p let151!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 122
(assert (eqmodP1 let129!p let108!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 123
(assert (eqmodP1 let127!p let106!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 124
(assert (eqmodP1 let125!p let104!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 125
(assert (eqmodP1 let123!p let102!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 126
(assert (eqmodP1 let121!p let100!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 127
(assert (eqmodP1 let119!p let98!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 128
(assert (eqmodP1 let117!p let96!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 129
(assert (eqmodP1 let115!p let94!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 130
(assert (eqmodP1 let113!p let92!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 131
(assert (eqmodP1 let111!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 132
(assert (eqmodP1 let109!p let88!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 133
(assert (eqmodP1 let56!p let55!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 134
(assert (eqmodP1 let53!p let52!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 135
(assert (eqmodP1 let50!p let49!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 136
(assert (eqmodP1 let47!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 137
(assert (eqmodP1 let44!p let43!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 138
(assert (eqmodP1 let41!p let40!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 139
(assert (eqmodP1 let38!p let37!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 140
(assert (eqmodP1 let35!p let34!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 141
(assert (eqmodP1 let32!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 142
(assert (eqmodP1 let28!p let27!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 143
(assert (eqmodP1 let25!p let24!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 144
(assert (eqmodP1 let22!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 145
(assert (eqmodP1 let19!p let18!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 146
(assert (eqmodP1 let16!p let15!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 147
(assert (eqmodP1 let13!p let12!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 148
(assert (eqmodP1 let10!p let9!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 149
(assert (eqmodP1 let7!p let6!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 150
(assert (eqmodP1 let4!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 151
(assert (not (eqmodP1 let1!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 152
(check-sat)
(exit)
