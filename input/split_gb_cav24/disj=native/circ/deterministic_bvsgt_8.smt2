; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvsgt_8.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 36/36/36/36 disj 0/0/0/0 neg 1/1/1/1 other 100/0/100/0; selectors 0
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
(declare-fun fresh_pf17_cmp_bit8 () Int)
(declare-fun fresh_pf8_cmp_bit8 () Int)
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
(declare-fun fresh_pf16_cmp_bit7 () Int)
(declare-fun fresh_pf15_cmp_bit6 () Int)
(declare-fun fresh_pf14_cmp_bit5 () Int)
(declare-fun fresh_pf13_cmp_bit4 () Int)
(declare-fun fresh_pf12_cmp_bit3 () Int)
(declare-fun fresh_pf11_cmp_bit2 () Int)
(declare-fun fresh_pf10_cmp_bit1 () Int)
(declare-fun fresh_pf9_cmp_bit0 () Int)
(declare-fun fresh_pf7_cmp_bit7 () Int)
(declare-fun fresh_pf6_cmp_bit6 () Int)
(declare-fun fresh_pf5_cmp_bit5 () Int)
(declare-fun fresh_pf4_cmp_bit4 () Int)
(declare-fun fresh_pf3_cmp_bit3 () Int)
(declare-fun fresh_pf2_cmp_bit2 () Int)
(declare-fun fresh_pf1_cmp_bit1 () Int)
(declare-fun fresh_pf0_cmp_bit0 () Int)
(define-fun let0 () Int fresh_pf17_cmp_bit8)
(define-fun let1 () Int fresh_pf8_cmp_bit8)
(define-fun let2 () Bool (= (mod (- let1 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let3 () Int b_def_2_bit7)
(define-fun let4 () Int b_def_1_bit7)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Int b_def_2_bit6)
(define-fun let7 () Int b_def_1_bit6)
(define-fun let8 () Bool (= (mod (- let7 let6) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Int b_def_2_bit5)
(define-fun let10 () Int b_def_1_bit5)
(define-fun let11 () Bool (= (mod (- let10 let9) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let12 () Int b_def_2_bit4)
(define-fun let13 () Int b_def_1_bit4)
(define-fun let14 () Bool (= (mod (- let13 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let15 () Int b_def_2_bit3)
(define-fun let16 () Int b_def_1_bit3)
(define-fun let17 () Bool (= (mod (- let16 let15) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let18 () Int b_def_2_bit2)
(define-fun let19 () Int b_def_1_bit2)
(define-fun let20 () Bool (= (mod (- let19 let18) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int b_def_2_bit1)
(define-fun let22 () Int b_def_1_bit1)
(define-fun let23 () Bool (= (mod (- let22 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let24 () Int b_def_2_bit0)
(define-fun let25 () Int b_def_1_bit0)
(define-fun let26 () Bool (= (mod (- let25 let24) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let27 () Bool (and let26 let23 let20 let17 let14 let11 let8 let5))
(define-fun let28 () Int a_def_2_bit7)
(define-fun let29 () Int a_def_1_bit7)
(define-fun let30 () Bool (= (mod (- let29 let28) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Int a_def_2_bit6)
(define-fun let32 () Int a_def_1_bit6)
(define-fun let33 () Bool (= (mod (- let32 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let34 () Int a_def_2_bit5)
(define-fun let35 () Int a_def_1_bit5)
(define-fun let36 () Bool (= (mod (- let35 let34) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let37 () Int a_def_2_bit4)
(define-fun let38 () Int a_def_1_bit4)
(define-fun let39 () Bool (= (mod (- let38 let37) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let40 () Int a_def_2_bit3)
(define-fun let41 () Int a_def_1_bit3)
(define-fun let42 () Bool (= (mod (- let41 let40) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let43 () Int a_def_2_bit2)
(define-fun let44 () Int a_def_1_bit2)
(define-fun let45 () Bool (= (mod (- let44 let43) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Int a_def_2_bit1)
(define-fun let47 () Int a_def_1_bit1)
(define-fun let48 () Bool (= (mod (- let47 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let49 () Int a_def_2_bit0)
(define-fun let50 () Int a_def_1_bit0)
(define-fun let51 () Bool (= (mod (- let50 let49) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let52 () Bool (and let51 let48 let45 let42 let39 let36 let33 let30))
(define-fun let53 () Bool (and let52 let27))
(define-fun let54 () Int 255)
(define-fun let55 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184385)
(define-fun let56 () Int (* let3 let55))
(define-fun let57 () Int 64)
(define-fun let58 () Int (* let6 let57))
(define-fun let59 () Int 32)
(define-fun let60 () Int (* let9 let59))
(define-fun let61 () Int 16)
(define-fun let62 () Int (* let12 let61))
(define-fun let63 () Int 8)
(define-fun let64 () Int (* let15 let63))
(define-fun let65 () Int 4)
(define-fun let66 () Int (* let18 let65))
(define-fun let67 () Int 2)
(define-fun let68 () Int (* let21 let67))
(define-fun let69 () Int (+ let24 let68 let66 let64 let62 let60 let58 let56))
(define-fun let70 () Int (- let69))
(define-fun let71 () Int (* let28 let55))
(define-fun let72 () Int (* let31 let57))
(define-fun let73 () Int (* let34 let59))
(define-fun let74 () Int (* let37 let61))
(define-fun let75 () Int (* let40 let63))
(define-fun let76 () Int (* let43 let65))
(define-fun let77 () Int (* let46 let67))
(define-fun let78 () Int (+ let49 let77 let76 let75 let74 let73 let72 let71))
(define-fun let79 () Int (+ let78 let70 let54))
(define-fun let80 () Int 256)
(define-fun let81 () Int (* let0 let80))
(define-fun let82 () Int 128)
(define-fun let83 () Int fresh_pf16_cmp_bit7)
(define-fun let84 () Int (* let83 let82))
(define-fun let85 () Int fresh_pf15_cmp_bit6)
(define-fun let86 () Int (* let85 let57))
(define-fun let87 () Int fresh_pf14_cmp_bit5)
(define-fun let88 () Int (* let87 let59))
(define-fun let89 () Int fresh_pf13_cmp_bit4)
(define-fun let90 () Int (* let89 let61))
(define-fun let91 () Int fresh_pf12_cmp_bit3)
(define-fun let92 () Int (* let91 let63))
(define-fun let93 () Int fresh_pf11_cmp_bit2)
(define-fun let94 () Int (* let93 let65))
(define-fun let95 () Int fresh_pf10_cmp_bit1)
(define-fun let96 () Int (* let95 let67))
(define-fun let97 () Int fresh_pf9_cmp_bit0)
(define-fun let98 () Int (+ let97 let96 let94 let92 let90 let88 let86 let84 let81))
(define-fun let99 () Bool (= (mod (- let98 let79) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let100 () Int (* let0 let0))
(define-fun let101 () Bool (= (mod (- let100 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let102 () Int (* let83 let83))
(define-fun let103 () Bool (= (mod (- let102 let83) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let104 () Int (* let85 let85))
(define-fun let105 () Bool (= (mod (- let104 let85) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let106 () Int (* let87 let87))
(define-fun let107 () Bool (= (mod (- let106 let87) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let108 () Int (* let89 let89))
(define-fun let109 () Bool (= (mod (- let108 let89) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let110 () Int (* let91 let91))
(define-fun let111 () Bool (= (mod (- let110 let91) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let112 () Int (* let93 let93))
(define-fun let113 () Bool (= (mod (- let112 let93) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let114 () Int (* let95 let95))
(define-fun let115 () Bool (= (mod (- let114 let95) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let116 () Int (* let97 let97))
(define-fun let117 () Bool (= (mod (- let116 let97) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let118 () Bool (and let117 let115 let113 let111 let109 let107 let105 let103 let101 let99))
(define-fun let119 () Int (* let4 let55))
(define-fun let120 () Int (* let7 let57))
(define-fun let121 () Int (* let10 let59))
(define-fun let122 () Int (* let13 let61))
(define-fun let123 () Int (* let16 let63))
(define-fun let124 () Int (* let19 let65))
(define-fun let125 () Int (* let22 let67))
(define-fun let126 () Int (+ let25 let125 let124 let123 let122 let121 let120 let119))
(define-fun let127 () Int (- let126))
(define-fun let128 () Int (* let29 let55))
(define-fun let129 () Int (* let32 let57))
(define-fun let130 () Int (* let35 let59))
(define-fun let131 () Int (* let38 let61))
(define-fun let132 () Int (* let41 let63))
(define-fun let133 () Int (* let44 let65))
(define-fun let134 () Int (* let47 let67))
(define-fun let135 () Int (+ let50 let134 let133 let132 let131 let130 let129 let128))
(define-fun let136 () Int (+ let135 let127 let54))
(define-fun let137 () Int (* let1 let80))
(define-fun let138 () Int fresh_pf7_cmp_bit7)
(define-fun let139 () Int (* let138 let82))
(define-fun let140 () Int fresh_pf6_cmp_bit6)
(define-fun let141 () Int (* let140 let57))
(define-fun let142 () Int fresh_pf5_cmp_bit5)
(define-fun let143 () Int (* let142 let59))
(define-fun let144 () Int fresh_pf4_cmp_bit4)
(define-fun let145 () Int (* let144 let61))
(define-fun let146 () Int fresh_pf3_cmp_bit3)
(define-fun let147 () Int (* let146 let63))
(define-fun let148 () Int fresh_pf2_cmp_bit2)
(define-fun let149 () Int (* let148 let65))
(define-fun let150 () Int fresh_pf1_cmp_bit1)
(define-fun let151 () Int (* let150 let67))
(define-fun let152 () Int fresh_pf0_cmp_bit0)
(define-fun let153 () Int (+ let152 let151 let149 let147 let145 let143 let141 let139 let137))
(define-fun let154 () Bool (= (mod (- let153 let136) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let155 () Int (* let1 let1))
(define-fun let156 () Bool (= (mod (- let155 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let157 () Int (* let138 let138))
(define-fun let158 () Bool (= (mod (- let157 let138) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let159 () Int (* let140 let140))
(define-fun let160 () Bool (= (mod (- let159 let140) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let161 () Int (* let142 let142))
(define-fun let162 () Bool (= (mod (- let161 let142) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let163 () Int (* let144 let144))
(define-fun let164 () Bool (= (mod (- let163 let144) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let165 () Int (* let146 let146))
(define-fun let166 () Bool (= (mod (- let165 let146) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let167 () Int (* let148 let148))
(define-fun let168 () Bool (= (mod (- let167 let148) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let169 () Int (* let150 let150))
(define-fun let170 () Bool (= (mod (- let169 let150) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let171 () Int (* let152 let152))
(define-fun let172 () Bool (= (mod (- let171 let152) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let173 () Bool (and let172 let170 let168 let166 let164 let162 let160 let158 let156 let154))
(define-fun let174 () Bool (and let173 let118 let53))
(define-fun let175 () Bool (=> let174 let2))
(define-fun let176 () Bool (not let175))
(define-fun let152!p () (Poly Int) (PConst fresh_pf0_cmp_bit0))
(define-fun let171!p () (Poly Int) (PMul let152!p let152!p))
(define-fun let150!p () (Poly Int) (PConst fresh_pf1_cmp_bit1))
(define-fun let169!p () (Poly Int) (PMul let150!p let150!p))
(define-fun let148!p () (Poly Int) (PConst fresh_pf2_cmp_bit2))
(define-fun let167!p () (Poly Int) (PMul let148!p let148!p))
(define-fun let146!p () (Poly Int) (PConst fresh_pf3_cmp_bit3))
(define-fun let165!p () (Poly Int) (PMul let146!p let146!p))
(define-fun let144!p () (Poly Int) (PConst fresh_pf4_cmp_bit4))
(define-fun let163!p () (Poly Int) (PMul let144!p let144!p))
(define-fun let142!p () (Poly Int) (PConst fresh_pf5_cmp_bit5))
(define-fun let161!p () (Poly Int) (PMul let142!p let142!p))
(define-fun let140!p () (Poly Int) (PConst fresh_pf6_cmp_bit6))
(define-fun let159!p () (Poly Int) (PMul let140!p let140!p))
(define-fun let138!p () (Poly Int) (PConst fresh_pf7_cmp_bit7))
(define-fun let157!p () (Poly Int) (PMul let138!p let138!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf8_cmp_bit8))
(define-fun let155!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let67!p () (Poly Int) (PConst 2))
(define-fun let151!p () (Poly Int) (PMul let150!p let67!p))
(define-fun let65!p () (Poly Int) (PConst 4))
(define-fun let149!p () (Poly Int) (PMul let148!p let65!p))
(define-fun let63!p () (Poly Int) (PConst 8))
(define-fun let147!p () (Poly Int) (PMul let146!p let63!p))
(define-fun let61!p () (Poly Int) (PConst 16))
(define-fun let145!p () (Poly Int) (PMul let144!p let61!p))
(define-fun let59!p () (Poly Int) (PConst 32))
(define-fun let143!p () (Poly Int) (PMul let142!p let59!p))
(define-fun let57!p () (Poly Int) (PConst 64))
(define-fun let141!p () (Poly Int) (PMul let140!p let57!p))
(define-fun let82!p () (Poly Int) (PConst 128))
(define-fun let139!p () (Poly Int) (PMul let138!p let82!p))
(define-fun let80!p () (Poly Int) (PConst 256))
(define-fun let137!p () (Poly Int) (PMul let1!p let80!p))
(define-fun let153!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let152!p let151!p) let149!p) let147!p) let145!p) let143!p) let141!p) let139!p) let137!p))
(define-fun let50!p () (Poly Int) (PConst a_def_1_bit0))
(define-fun let47!p () (Poly Int) (PConst a_def_1_bit1))
(define-fun let134!p () (Poly Int) (PMul let47!p let67!p))
(define-fun let44!p () (Poly Int) (PConst a_def_1_bit2))
(define-fun let133!p () (Poly Int) (PMul let44!p let65!p))
(define-fun let41!p () (Poly Int) (PConst a_def_1_bit3))
(define-fun let132!p () (Poly Int) (PMul let41!p let63!p))
(define-fun let38!p () (Poly Int) (PConst a_def_1_bit4))
(define-fun let131!p () (Poly Int) (PMul let38!p let61!p))
(define-fun let35!p () (Poly Int) (PConst a_def_1_bit5))
(define-fun let130!p () (Poly Int) (PMul let35!p let59!p))
(define-fun let32!p () (Poly Int) (PConst a_def_1_bit6))
(define-fun let129!p () (Poly Int) (PMul let32!p let57!p))
(define-fun let29!p () (Poly Int) (PConst a_def_1_bit7))
(define-fun let55!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184385))
(define-fun let128!p () (Poly Int) (PMul let29!p let55!p))
(define-fun let135!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let50!p let134!p) let133!p) let132!p) let131!p) let130!p) let129!p) let128!p))
(define-fun let25!p () (Poly Int) (PConst b_def_1_bit0))
(define-fun let22!p () (Poly Int) (PConst b_def_1_bit1))
(define-fun let125!p () (Poly Int) (PMul let22!p let67!p))
(define-fun let19!p () (Poly Int) (PConst b_def_1_bit2))
(define-fun let124!p () (Poly Int) (PMul let19!p let65!p))
(define-fun let16!p () (Poly Int) (PConst b_def_1_bit3))
(define-fun let123!p () (Poly Int) (PMul let16!p let63!p))
(define-fun let13!p () (Poly Int) (PConst b_def_1_bit4))
(define-fun let122!p () (Poly Int) (PMul let13!p let61!p))
(define-fun let10!p () (Poly Int) (PConst b_def_1_bit5))
(define-fun let121!p () (Poly Int) (PMul let10!p let59!p))
(define-fun let7!p () (Poly Int) (PConst b_def_1_bit6))
(define-fun let120!p () (Poly Int) (PMul let7!p let57!p))
(define-fun let4!p () (Poly Int) (PConst b_def_1_bit7))
(define-fun let119!p () (Poly Int) (PMul let4!p let55!p))
(define-fun let126!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let25!p let125!p) let124!p) let123!p) let122!p) let121!p) let120!p) let119!p))
(define-fun let127!p () (Poly Int) (PNeg let126!p))
(define-fun let54!p () (Poly Int) (PConst 255))
(define-fun let136!p () (Poly Int) (PAdd (PAdd let135!p let127!p) let54!p))
(define-fun let97!p () (Poly Int) (PConst fresh_pf9_cmp_bit0))
(define-fun let116!p () (Poly Int) (PMul let97!p let97!p))
(define-fun let95!p () (Poly Int) (PConst fresh_pf10_cmp_bit1))
(define-fun let114!p () (Poly Int) (PMul let95!p let95!p))
(define-fun let93!p () (Poly Int) (PConst fresh_pf11_cmp_bit2))
(define-fun let112!p () (Poly Int) (PMul let93!p let93!p))
(define-fun let91!p () (Poly Int) (PConst fresh_pf12_cmp_bit3))
(define-fun let110!p () (Poly Int) (PMul let91!p let91!p))
(define-fun let89!p () (Poly Int) (PConst fresh_pf13_cmp_bit4))
(define-fun let108!p () (Poly Int) (PMul let89!p let89!p))
(define-fun let87!p () (Poly Int) (PConst fresh_pf14_cmp_bit5))
(define-fun let106!p () (Poly Int) (PMul let87!p let87!p))
(define-fun let85!p () (Poly Int) (PConst fresh_pf15_cmp_bit6))
(define-fun let104!p () (Poly Int) (PMul let85!p let85!p))
(define-fun let83!p () (Poly Int) (PConst fresh_pf16_cmp_bit7))
(define-fun let102!p () (Poly Int) (PMul let83!p let83!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf17_cmp_bit8))
(define-fun let100!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let96!p () (Poly Int) (PMul let95!p let67!p))
(define-fun let94!p () (Poly Int) (PMul let93!p let65!p))
(define-fun let92!p () (Poly Int) (PMul let91!p let63!p))
(define-fun let90!p () (Poly Int) (PMul let89!p let61!p))
(define-fun let88!p () (Poly Int) (PMul let87!p let59!p))
(define-fun let86!p () (Poly Int) (PMul let85!p let57!p))
(define-fun let84!p () (Poly Int) (PMul let83!p let82!p))
(define-fun let81!p () (Poly Int) (PMul let0!p let80!p))
(define-fun let98!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let97!p let96!p) let94!p) let92!p) let90!p) let88!p) let86!p) let84!p) let81!p))
(define-fun let49!p () (Poly Int) (PConst a_def_2_bit0))
(define-fun let46!p () (Poly Int) (PConst a_def_2_bit1))
(define-fun let77!p () (Poly Int) (PMul let46!p let67!p))
(define-fun let43!p () (Poly Int) (PConst a_def_2_bit2))
(define-fun let76!p () (Poly Int) (PMul let43!p let65!p))
(define-fun let40!p () (Poly Int) (PConst a_def_2_bit3))
(define-fun let75!p () (Poly Int) (PMul let40!p let63!p))
(define-fun let37!p () (Poly Int) (PConst a_def_2_bit4))
(define-fun let74!p () (Poly Int) (PMul let37!p let61!p))
(define-fun let34!p () (Poly Int) (PConst a_def_2_bit5))
(define-fun let73!p () (Poly Int) (PMul let34!p let59!p))
(define-fun let31!p () (Poly Int) (PConst a_def_2_bit6))
(define-fun let72!p () (Poly Int) (PMul let31!p let57!p))
(define-fun let28!p () (Poly Int) (PConst a_def_2_bit7))
(define-fun let71!p () (Poly Int) (PMul let28!p let55!p))
(define-fun let78!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let49!p let77!p) let76!p) let75!p) let74!p) let73!p) let72!p) let71!p))
(define-fun let24!p () (Poly Int) (PConst b_def_2_bit0))
(define-fun let21!p () (Poly Int) (PConst b_def_2_bit1))
(define-fun let68!p () (Poly Int) (PMul let21!p let67!p))
(define-fun let18!p () (Poly Int) (PConst b_def_2_bit2))
(define-fun let66!p () (Poly Int) (PMul let18!p let65!p))
(define-fun let15!p () (Poly Int) (PConst b_def_2_bit3))
(define-fun let64!p () (Poly Int) (PMul let15!p let63!p))
(define-fun let12!p () (Poly Int) (PConst b_def_2_bit4))
(define-fun let62!p () (Poly Int) (PMul let12!p let61!p))
(define-fun let9!p () (Poly Int) (PConst b_def_2_bit5))
(define-fun let60!p () (Poly Int) (PMul let9!p let59!p))
(define-fun let6!p () (Poly Int) (PConst b_def_2_bit6))
(define-fun let58!p () (Poly Int) (PMul let6!p let57!p))
(define-fun let3!p () (Poly Int) (PConst b_def_2_bit7))
(define-fun let56!p () (Poly Int) (PMul let3!p let55!p))
(define-fun let69!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let24!p let68!p) let66!p) let64!p) let62!p) let60!p) let58!p) let56!p))
(define-fun let70!p () (Poly Int) (PNeg let69!p))
(define-fun let79!p () (Poly Int) (PAdd (PAdd let78!p let70!p) let54!p))
; native part
(assert (>= fresh_pf17_cmp_bit8 0)) ; native 0
(assert (< fresh_pf17_cmp_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf8_cmp_bit8 0)) ; native 2
(assert (< fresh_pf8_cmp_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= b_def_2_bit7 0)) ; native 4
(assert (< b_def_2_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= b_def_1_bit7 0)) ; native 6
(assert (< b_def_1_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= b_def_2_bit6 0)) ; native 8
(assert (< b_def_2_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= b_def_1_bit6 0)) ; native 10
(assert (< b_def_1_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= b_def_2_bit5 0)) ; native 12
(assert (< b_def_2_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= b_def_1_bit5 0)) ; native 14
(assert (< b_def_1_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= b_def_2_bit4 0)) ; native 16
(assert (< b_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= b_def_1_bit4 0)) ; native 18
(assert (< b_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= b_def_2_bit3 0)) ; native 20
(assert (< b_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= b_def_1_bit3 0)) ; native 22
(assert (< b_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= b_def_2_bit2 0)) ; native 24
(assert (< b_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= b_def_1_bit2 0)) ; native 26
(assert (< b_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= b_def_2_bit1 0)) ; native 28
(assert (< b_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= b_def_1_bit1 0)) ; native 30
(assert (< b_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= b_def_2_bit0 0)) ; native 32
(assert (< b_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= b_def_1_bit0 0)) ; native 34
(assert (< b_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= a_def_2_bit7 0)) ; native 36
(assert (< a_def_2_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= a_def_1_bit7 0)) ; native 38
(assert (< a_def_1_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= a_def_2_bit6 0)) ; native 40
(assert (< a_def_2_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= a_def_1_bit6 0)) ; native 42
(assert (< a_def_1_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= a_def_2_bit5 0)) ; native 44
(assert (< a_def_2_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= a_def_1_bit5 0)) ; native 46
(assert (< a_def_1_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= a_def_2_bit4 0)) ; native 48
(assert (< a_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= a_def_1_bit4 0)) ; native 50
(assert (< a_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= a_def_2_bit3 0)) ; native 52
(assert (< a_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= a_def_1_bit3 0)) ; native 54
(assert (< a_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= a_def_2_bit2 0)) ; native 56
(assert (< a_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= a_def_1_bit2 0)) ; native 58
(assert (< a_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= a_def_2_bit1 0)) ; native 60
(assert (< a_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= a_def_1_bit1 0)) ; native 62
(assert (< a_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= a_def_2_bit0 0)) ; native 64
(assert (< a_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= a_def_1_bit0 0)) ; native 66
(assert (< a_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= fresh_pf16_cmp_bit7 0)) ; native 68
(assert (< fresh_pf16_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= fresh_pf15_cmp_bit6 0)) ; native 70
(assert (< fresh_pf15_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= fresh_pf14_cmp_bit5 0)) ; native 72
(assert (< fresh_pf14_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= fresh_pf13_cmp_bit4 0)) ; native 74
(assert (< fresh_pf13_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert (>= fresh_pf12_cmp_bit3 0)) ; native 76
(assert (< fresh_pf12_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 77
(assert (>= fresh_pf11_cmp_bit2 0)) ; native 78
(assert (< fresh_pf11_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 79
(assert (>= fresh_pf10_cmp_bit1 0)) ; native 80
(assert (< fresh_pf10_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 81
(assert (>= fresh_pf9_cmp_bit0 0)) ; native 82
(assert (< fresh_pf9_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 83
(assert (>= fresh_pf7_cmp_bit7 0)) ; native 84
(assert (< fresh_pf7_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 85
(assert (>= fresh_pf6_cmp_bit6 0)) ; native 86
(assert (< fresh_pf6_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 87
(assert (>= fresh_pf5_cmp_bit5 0)) ; native 88
(assert (< fresh_pf5_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 89
(assert (>= fresh_pf4_cmp_bit4 0)) ; native 90
(assert (< fresh_pf4_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 91
(assert (>= fresh_pf3_cmp_bit3 0)) ; native 92
(assert (< fresh_pf3_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 93
(assert (>= fresh_pf2_cmp_bit2 0)) ; native 94
(assert (< fresh_pf2_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 95
(assert (>= fresh_pf1_cmp_bit1 0)) ; native 96
(assert (< fresh_pf1_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 97
(assert (>= fresh_pf0_cmp_bit0 0)) ; native 98
(assert (< fresh_pf0_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 99
(assert let172) ; native 100
(assert let170) ; native 101
(assert let168) ; native 102
(assert let166) ; native 103
(assert let164) ; native 104
(assert let162) ; native 105
(assert let160) ; native 106
(assert let158) ; native 107
(assert let156) ; native 108
(assert let154) ; native 109
(assert let117) ; native 110
(assert let115) ; native 111
(assert let113) ; native 112
(assert let111) ; native 113
(assert let109) ; native 114
(assert let107) ; native 115
(assert let105) ; native 116
(assert let103) ; native 117
(assert let101) ; native 118
(assert let99) ; native 119
(assert let51) ; native 120
(assert let48) ; native 121
(assert let45) ; native 122
(assert let42) ; native 123
(assert let39) ; native 124
(assert let36) ; native 125
(assert let33) ; native 126
(assert let30) ; native 127
(assert let26) ; native 128
(assert let23) ; native 129
(assert let20) ; native 130
(assert let17) ; native 131
(assert let14) ; native 132
(assert let11) ; native 133
(assert let8) ; native 134
(assert let5) ; native 135
(assert (not let2)) ; native 136
; algebraic part
(assert (eqmodP1 let171!p let152!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 100
(assert (eqmodP1 let169!p let150!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 101
(assert (eqmodP1 let167!p let148!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 102
(assert (eqmodP1 let165!p let146!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 103
(assert (eqmodP1 let163!p let144!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 104
(assert (eqmodP1 let161!p let142!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 105
(assert (eqmodP1 let159!p let140!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 106
(assert (eqmodP1 let157!p let138!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 107
(assert (eqmodP1 let155!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 108
(assert (eqmodP1 let153!p let136!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 109
(assert (eqmodP1 let116!p let97!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 110
(assert (eqmodP1 let114!p let95!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 111
(assert (eqmodP1 let112!p let93!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 112
(assert (eqmodP1 let110!p let91!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 113
(assert (eqmodP1 let108!p let89!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 114
(assert (eqmodP1 let106!p let87!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 115
(assert (eqmodP1 let104!p let85!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 116
(assert (eqmodP1 let102!p let83!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 117
(assert (eqmodP1 let100!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 118
(assert (eqmodP1 let98!p let79!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 119
(assert (eqmodP1 let50!p let49!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 120
(assert (eqmodP1 let47!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 121
(assert (eqmodP1 let44!p let43!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 122
(assert (eqmodP1 let41!p let40!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 123
(assert (eqmodP1 let38!p let37!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 124
(assert (eqmodP1 let35!p let34!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 125
(assert (eqmodP1 let32!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 126
(assert (eqmodP1 let29!p let28!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 127
(assert (eqmodP1 let25!p let24!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 128
(assert (eqmodP1 let22!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 129
(assert (eqmodP1 let19!p let18!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 130
(assert (eqmodP1 let16!p let15!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 131
(assert (eqmodP1 let13!p let12!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 132
(assert (eqmodP1 let10!p let9!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 133
(assert (eqmodP1 let7!p let6!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 134
(assert (eqmodP1 let4!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 135
(assert (not (eqmodP1 let1!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 136
(check-sat)
(exit)
