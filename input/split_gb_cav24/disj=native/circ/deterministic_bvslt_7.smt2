; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvslt_7.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 32/32/32/32 disj 0/0/0/0 neg 1/1/1/1 other 88/0/88/0; selectors 0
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
(declare-fun fresh_pf15_cmp_bit7 () Int)
(declare-fun fresh_pf7_cmp_bit7 () Int)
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
(declare-fun fresh_pf14_cmp_bit6 () Int)
(declare-fun fresh_pf13_cmp_bit5 () Int)
(declare-fun fresh_pf12_cmp_bit4 () Int)
(declare-fun fresh_pf11_cmp_bit3 () Int)
(declare-fun fresh_pf10_cmp_bit2 () Int)
(declare-fun fresh_pf9_cmp_bit1 () Int)
(declare-fun fresh_pf8_cmp_bit0 () Int)
(declare-fun fresh_pf6_cmp_bit6 () Int)
(declare-fun fresh_pf5_cmp_bit5 () Int)
(declare-fun fresh_pf4_cmp_bit4 () Int)
(declare-fun fresh_pf3_cmp_bit3 () Int)
(declare-fun fresh_pf2_cmp_bit2 () Int)
(declare-fun fresh_pf1_cmp_bit1 () Int)
(declare-fun fresh_pf0_cmp_bit0 () Int)
(define-fun let0 () Int fresh_pf15_cmp_bit7)
(define-fun let1 () Int fresh_pf7_cmp_bit7)
(define-fun let2 () Bool (= (mod (- let1 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let3 () Int b_def_2_bit6)
(define-fun let4 () Int b_def_1_bit6)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Int b_def_2_bit5)
(define-fun let7 () Int b_def_1_bit5)
(define-fun let8 () Bool (= (mod (- let7 let6) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Int b_def_2_bit4)
(define-fun let10 () Int b_def_1_bit4)
(define-fun let11 () Bool (= (mod (- let10 let9) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let12 () Int b_def_2_bit3)
(define-fun let13 () Int b_def_1_bit3)
(define-fun let14 () Bool (= (mod (- let13 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let15 () Int b_def_2_bit2)
(define-fun let16 () Int b_def_1_bit2)
(define-fun let17 () Bool (= (mod (- let16 let15) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let18 () Int b_def_2_bit1)
(define-fun let19 () Int b_def_1_bit1)
(define-fun let20 () Bool (= (mod (- let19 let18) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int b_def_2_bit0)
(define-fun let22 () Int b_def_1_bit0)
(define-fun let23 () Bool (= (mod (- let22 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let24 () Bool (and let23 let20 let17 let14 let11 let8 let5))
(define-fun let25 () Int a_def_2_bit6)
(define-fun let26 () Int a_def_1_bit6)
(define-fun let27 () Bool (= (mod (- let26 let25) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let28 () Int a_def_2_bit5)
(define-fun let29 () Int a_def_1_bit5)
(define-fun let30 () Bool (= (mod (- let29 let28) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Int a_def_2_bit4)
(define-fun let32 () Int a_def_1_bit4)
(define-fun let33 () Bool (= (mod (- let32 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let34 () Int a_def_2_bit3)
(define-fun let35 () Int a_def_1_bit3)
(define-fun let36 () Bool (= (mod (- let35 let34) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let37 () Int a_def_2_bit2)
(define-fun let38 () Int a_def_1_bit2)
(define-fun let39 () Bool (= (mod (- let38 let37) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let40 () Int a_def_2_bit1)
(define-fun let41 () Int a_def_1_bit1)
(define-fun let42 () Bool (= (mod (- let41 let40) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let43 () Int a_def_2_bit0)
(define-fun let44 () Int a_def_1_bit0)
(define-fun let45 () Bool (= (mod (- let44 let43) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Bool (and let45 let42 let39 let36 let33 let30 let27))
(define-fun let47 () Bool (and let46 let24))
(define-fun let48 () Int 127)
(define-fun let49 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184449)
(define-fun let50 () Int (* let25 let49))
(define-fun let51 () Int 32)
(define-fun let52 () Int (* let28 let51))
(define-fun let53 () Int 16)
(define-fun let54 () Int (* let31 let53))
(define-fun let55 () Int 8)
(define-fun let56 () Int (* let34 let55))
(define-fun let57 () Int 4)
(define-fun let58 () Int (* let37 let57))
(define-fun let59 () Int 2)
(define-fun let60 () Int (* let40 let59))
(define-fun let61 () Int (+ let43 let60 let58 let56 let54 let52 let50))
(define-fun let62 () Int (- let61))
(define-fun let63 () Int (* let3 let49))
(define-fun let64 () Int (* let6 let51))
(define-fun let65 () Int (* let9 let53))
(define-fun let66 () Int (* let12 let55))
(define-fun let67 () Int (* let15 let57))
(define-fun let68 () Int (* let18 let59))
(define-fun let69 () Int (+ let21 let68 let67 let66 let65 let64 let63))
(define-fun let70 () Int (+ let69 let62 let48))
(define-fun let71 () Int 128)
(define-fun let72 () Int (* let0 let71))
(define-fun let73 () Int 64)
(define-fun let74 () Int fresh_pf14_cmp_bit6)
(define-fun let75 () Int (* let74 let73))
(define-fun let76 () Int fresh_pf13_cmp_bit5)
(define-fun let77 () Int (* let76 let51))
(define-fun let78 () Int fresh_pf12_cmp_bit4)
(define-fun let79 () Int (* let78 let53))
(define-fun let80 () Int fresh_pf11_cmp_bit3)
(define-fun let81 () Int (* let80 let55))
(define-fun let82 () Int fresh_pf10_cmp_bit2)
(define-fun let83 () Int (* let82 let57))
(define-fun let84 () Int fresh_pf9_cmp_bit1)
(define-fun let85 () Int (* let84 let59))
(define-fun let86 () Int fresh_pf8_cmp_bit0)
(define-fun let87 () Int (+ let86 let85 let83 let81 let79 let77 let75 let72))
(define-fun let88 () Bool (= (mod (- let87 let70) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let89 () Int (* let0 let0))
(define-fun let90 () Bool (= (mod (- let89 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let91 () Int (* let74 let74))
(define-fun let92 () Bool (= (mod (- let91 let74) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let93 () Int (* let76 let76))
(define-fun let94 () Bool (= (mod (- let93 let76) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let95 () Int (* let78 let78))
(define-fun let96 () Bool (= (mod (- let95 let78) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let97 () Int (* let80 let80))
(define-fun let98 () Bool (= (mod (- let97 let80) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let99 () Int (* let82 let82))
(define-fun let100 () Bool (= (mod (- let99 let82) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let101 () Int (* let84 let84))
(define-fun let102 () Bool (= (mod (- let101 let84) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let103 () Int (* let86 let86))
(define-fun let104 () Bool (= (mod (- let103 let86) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let105 () Bool (and let104 let102 let100 let98 let96 let94 let92 let90 let88))
(define-fun let106 () Int (* let26 let49))
(define-fun let107 () Int (* let29 let51))
(define-fun let108 () Int (* let32 let53))
(define-fun let109 () Int (* let35 let55))
(define-fun let110 () Int (* let38 let57))
(define-fun let111 () Int (* let41 let59))
(define-fun let112 () Int (+ let44 let111 let110 let109 let108 let107 let106))
(define-fun let113 () Int (- let112))
(define-fun let114 () Int (* let4 let49))
(define-fun let115 () Int (* let7 let51))
(define-fun let116 () Int (* let10 let53))
(define-fun let117 () Int (* let13 let55))
(define-fun let118 () Int (* let16 let57))
(define-fun let119 () Int (* let19 let59))
(define-fun let120 () Int (+ let22 let119 let118 let117 let116 let115 let114))
(define-fun let121 () Int (+ let120 let113 let48))
(define-fun let122 () Int (* let1 let71))
(define-fun let123 () Int fresh_pf6_cmp_bit6)
(define-fun let124 () Int (* let123 let73))
(define-fun let125 () Int fresh_pf5_cmp_bit5)
(define-fun let126 () Int (* let125 let51))
(define-fun let127 () Int fresh_pf4_cmp_bit4)
(define-fun let128 () Int (* let127 let53))
(define-fun let129 () Int fresh_pf3_cmp_bit3)
(define-fun let130 () Int (* let129 let55))
(define-fun let131 () Int fresh_pf2_cmp_bit2)
(define-fun let132 () Int (* let131 let57))
(define-fun let133 () Int fresh_pf1_cmp_bit1)
(define-fun let134 () Int (* let133 let59))
(define-fun let135 () Int fresh_pf0_cmp_bit0)
(define-fun let136 () Int (+ let135 let134 let132 let130 let128 let126 let124 let122))
(define-fun let137 () Bool (= (mod (- let136 let121) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let138 () Int (* let1 let1))
(define-fun let139 () Bool (= (mod (- let138 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let140 () Int (* let123 let123))
(define-fun let141 () Bool (= (mod (- let140 let123) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let142 () Int (* let125 let125))
(define-fun let143 () Bool (= (mod (- let142 let125) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let144 () Int (* let127 let127))
(define-fun let145 () Bool (= (mod (- let144 let127) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let146 () Int (* let129 let129))
(define-fun let147 () Bool (= (mod (- let146 let129) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let148 () Int (* let131 let131))
(define-fun let149 () Bool (= (mod (- let148 let131) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let150 () Int (* let133 let133))
(define-fun let151 () Bool (= (mod (- let150 let133) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let152 () Int (* let135 let135))
(define-fun let153 () Bool (= (mod (- let152 let135) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let154 () Bool (and let153 let151 let149 let147 let145 let143 let141 let139 let137))
(define-fun let155 () Bool (and let154 let105 let47))
(define-fun let156 () Bool (=> let155 let2))
(define-fun let157 () Bool (not let156))
(define-fun let135!p () (Poly Int) (PConst fresh_pf0_cmp_bit0))
(define-fun let152!p () (Poly Int) (PMul let135!p let135!p))
(define-fun let133!p () (Poly Int) (PConst fresh_pf1_cmp_bit1))
(define-fun let150!p () (Poly Int) (PMul let133!p let133!p))
(define-fun let131!p () (Poly Int) (PConst fresh_pf2_cmp_bit2))
(define-fun let148!p () (Poly Int) (PMul let131!p let131!p))
(define-fun let129!p () (Poly Int) (PConst fresh_pf3_cmp_bit3))
(define-fun let146!p () (Poly Int) (PMul let129!p let129!p))
(define-fun let127!p () (Poly Int) (PConst fresh_pf4_cmp_bit4))
(define-fun let144!p () (Poly Int) (PMul let127!p let127!p))
(define-fun let125!p () (Poly Int) (PConst fresh_pf5_cmp_bit5))
(define-fun let142!p () (Poly Int) (PMul let125!p let125!p))
(define-fun let123!p () (Poly Int) (PConst fresh_pf6_cmp_bit6))
(define-fun let140!p () (Poly Int) (PMul let123!p let123!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf7_cmp_bit7))
(define-fun let138!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let59!p () (Poly Int) (PConst 2))
(define-fun let134!p () (Poly Int) (PMul let133!p let59!p))
(define-fun let57!p () (Poly Int) (PConst 4))
(define-fun let132!p () (Poly Int) (PMul let131!p let57!p))
(define-fun let55!p () (Poly Int) (PConst 8))
(define-fun let130!p () (Poly Int) (PMul let129!p let55!p))
(define-fun let53!p () (Poly Int) (PConst 16))
(define-fun let128!p () (Poly Int) (PMul let127!p let53!p))
(define-fun let51!p () (Poly Int) (PConst 32))
(define-fun let126!p () (Poly Int) (PMul let125!p let51!p))
(define-fun let73!p () (Poly Int) (PConst 64))
(define-fun let124!p () (Poly Int) (PMul let123!p let73!p))
(define-fun let71!p () (Poly Int) (PConst 128))
(define-fun let122!p () (Poly Int) (PMul let1!p let71!p))
(define-fun let136!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let135!p let134!p) let132!p) let130!p) let128!p) let126!p) let124!p) let122!p))
(define-fun let22!p () (Poly Int) (PConst b_def_1_bit0))
(define-fun let19!p () (Poly Int) (PConst b_def_1_bit1))
(define-fun let119!p () (Poly Int) (PMul let19!p let59!p))
(define-fun let16!p () (Poly Int) (PConst b_def_1_bit2))
(define-fun let118!p () (Poly Int) (PMul let16!p let57!p))
(define-fun let13!p () (Poly Int) (PConst b_def_1_bit3))
(define-fun let117!p () (Poly Int) (PMul let13!p let55!p))
(define-fun let10!p () (Poly Int) (PConst b_def_1_bit4))
(define-fun let116!p () (Poly Int) (PMul let10!p let53!p))
(define-fun let7!p () (Poly Int) (PConst b_def_1_bit5))
(define-fun let115!p () (Poly Int) (PMul let7!p let51!p))
(define-fun let4!p () (Poly Int) (PConst b_def_1_bit6))
(define-fun let49!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184449))
(define-fun let114!p () (Poly Int) (PMul let4!p let49!p))
(define-fun let120!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let22!p let119!p) let118!p) let117!p) let116!p) let115!p) let114!p))
(define-fun let44!p () (Poly Int) (PConst a_def_1_bit0))
(define-fun let41!p () (Poly Int) (PConst a_def_1_bit1))
(define-fun let111!p () (Poly Int) (PMul let41!p let59!p))
(define-fun let38!p () (Poly Int) (PConst a_def_1_bit2))
(define-fun let110!p () (Poly Int) (PMul let38!p let57!p))
(define-fun let35!p () (Poly Int) (PConst a_def_1_bit3))
(define-fun let109!p () (Poly Int) (PMul let35!p let55!p))
(define-fun let32!p () (Poly Int) (PConst a_def_1_bit4))
(define-fun let108!p () (Poly Int) (PMul let32!p let53!p))
(define-fun let29!p () (Poly Int) (PConst a_def_1_bit5))
(define-fun let107!p () (Poly Int) (PMul let29!p let51!p))
(define-fun let26!p () (Poly Int) (PConst a_def_1_bit6))
(define-fun let106!p () (Poly Int) (PMul let26!p let49!p))
(define-fun let112!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let44!p let111!p) let110!p) let109!p) let108!p) let107!p) let106!p))
(define-fun let113!p () (Poly Int) (PNeg let112!p))
(define-fun let48!p () (Poly Int) (PConst 127))
(define-fun let121!p () (Poly Int) (PAdd (PAdd let120!p let113!p) let48!p))
(define-fun let86!p () (Poly Int) (PConst fresh_pf8_cmp_bit0))
(define-fun let103!p () (Poly Int) (PMul let86!p let86!p))
(define-fun let84!p () (Poly Int) (PConst fresh_pf9_cmp_bit1))
(define-fun let101!p () (Poly Int) (PMul let84!p let84!p))
(define-fun let82!p () (Poly Int) (PConst fresh_pf10_cmp_bit2))
(define-fun let99!p () (Poly Int) (PMul let82!p let82!p))
(define-fun let80!p () (Poly Int) (PConst fresh_pf11_cmp_bit3))
(define-fun let97!p () (Poly Int) (PMul let80!p let80!p))
(define-fun let78!p () (Poly Int) (PConst fresh_pf12_cmp_bit4))
(define-fun let95!p () (Poly Int) (PMul let78!p let78!p))
(define-fun let76!p () (Poly Int) (PConst fresh_pf13_cmp_bit5))
(define-fun let93!p () (Poly Int) (PMul let76!p let76!p))
(define-fun let74!p () (Poly Int) (PConst fresh_pf14_cmp_bit6))
(define-fun let91!p () (Poly Int) (PMul let74!p let74!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf15_cmp_bit7))
(define-fun let89!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let85!p () (Poly Int) (PMul let84!p let59!p))
(define-fun let83!p () (Poly Int) (PMul let82!p let57!p))
(define-fun let81!p () (Poly Int) (PMul let80!p let55!p))
(define-fun let79!p () (Poly Int) (PMul let78!p let53!p))
(define-fun let77!p () (Poly Int) (PMul let76!p let51!p))
(define-fun let75!p () (Poly Int) (PMul let74!p let73!p))
(define-fun let72!p () (Poly Int) (PMul let0!p let71!p))
(define-fun let87!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let86!p let85!p) let83!p) let81!p) let79!p) let77!p) let75!p) let72!p))
(define-fun let21!p () (Poly Int) (PConst b_def_2_bit0))
(define-fun let18!p () (Poly Int) (PConst b_def_2_bit1))
(define-fun let68!p () (Poly Int) (PMul let18!p let59!p))
(define-fun let15!p () (Poly Int) (PConst b_def_2_bit2))
(define-fun let67!p () (Poly Int) (PMul let15!p let57!p))
(define-fun let12!p () (Poly Int) (PConst b_def_2_bit3))
(define-fun let66!p () (Poly Int) (PMul let12!p let55!p))
(define-fun let9!p () (Poly Int) (PConst b_def_2_bit4))
(define-fun let65!p () (Poly Int) (PMul let9!p let53!p))
(define-fun let6!p () (Poly Int) (PConst b_def_2_bit5))
(define-fun let64!p () (Poly Int) (PMul let6!p let51!p))
(define-fun let3!p () (Poly Int) (PConst b_def_2_bit6))
(define-fun let63!p () (Poly Int) (PMul let3!p let49!p))
(define-fun let69!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let21!p let68!p) let67!p) let66!p) let65!p) let64!p) let63!p))
(define-fun let43!p () (Poly Int) (PConst a_def_2_bit0))
(define-fun let40!p () (Poly Int) (PConst a_def_2_bit1))
(define-fun let60!p () (Poly Int) (PMul let40!p let59!p))
(define-fun let37!p () (Poly Int) (PConst a_def_2_bit2))
(define-fun let58!p () (Poly Int) (PMul let37!p let57!p))
(define-fun let34!p () (Poly Int) (PConst a_def_2_bit3))
(define-fun let56!p () (Poly Int) (PMul let34!p let55!p))
(define-fun let31!p () (Poly Int) (PConst a_def_2_bit4))
(define-fun let54!p () (Poly Int) (PMul let31!p let53!p))
(define-fun let28!p () (Poly Int) (PConst a_def_2_bit5))
(define-fun let52!p () (Poly Int) (PMul let28!p let51!p))
(define-fun let25!p () (Poly Int) (PConst a_def_2_bit6))
(define-fun let50!p () (Poly Int) (PMul let25!p let49!p))
(define-fun let61!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let43!p let60!p) let58!p) let56!p) let54!p) let52!p) let50!p))
(define-fun let62!p () (Poly Int) (PNeg let61!p))
(define-fun let70!p () (Poly Int) (PAdd (PAdd let69!p let62!p) let48!p))
; native part
(assert (>= fresh_pf15_cmp_bit7 0)) ; native 0
(assert (< fresh_pf15_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf7_cmp_bit7 0)) ; native 2
(assert (< fresh_pf7_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= b_def_2_bit6 0)) ; native 4
(assert (< b_def_2_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= b_def_1_bit6 0)) ; native 6
(assert (< b_def_1_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= b_def_2_bit5 0)) ; native 8
(assert (< b_def_2_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= b_def_1_bit5 0)) ; native 10
(assert (< b_def_1_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= b_def_2_bit4 0)) ; native 12
(assert (< b_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= b_def_1_bit4 0)) ; native 14
(assert (< b_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= b_def_2_bit3 0)) ; native 16
(assert (< b_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= b_def_1_bit3 0)) ; native 18
(assert (< b_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= b_def_2_bit2 0)) ; native 20
(assert (< b_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= b_def_1_bit2 0)) ; native 22
(assert (< b_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= b_def_2_bit1 0)) ; native 24
(assert (< b_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= b_def_1_bit1 0)) ; native 26
(assert (< b_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= b_def_2_bit0 0)) ; native 28
(assert (< b_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= b_def_1_bit0 0)) ; native 30
(assert (< b_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= a_def_2_bit6 0)) ; native 32
(assert (< a_def_2_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= a_def_1_bit6 0)) ; native 34
(assert (< a_def_1_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= a_def_2_bit5 0)) ; native 36
(assert (< a_def_2_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= a_def_1_bit5 0)) ; native 38
(assert (< a_def_1_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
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
(assert (>= fresh_pf14_cmp_bit6 0)) ; native 60
(assert (< fresh_pf14_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= fresh_pf13_cmp_bit5 0)) ; native 62
(assert (< fresh_pf13_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= fresh_pf12_cmp_bit4 0)) ; native 64
(assert (< fresh_pf12_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= fresh_pf11_cmp_bit3 0)) ; native 66
(assert (< fresh_pf11_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= fresh_pf10_cmp_bit2 0)) ; native 68
(assert (< fresh_pf10_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= fresh_pf9_cmp_bit1 0)) ; native 70
(assert (< fresh_pf9_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= fresh_pf8_cmp_bit0 0)) ; native 72
(assert (< fresh_pf8_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= fresh_pf6_cmp_bit6 0)) ; native 74
(assert (< fresh_pf6_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert (>= fresh_pf5_cmp_bit5 0)) ; native 76
(assert (< fresh_pf5_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 77
(assert (>= fresh_pf4_cmp_bit4 0)) ; native 78
(assert (< fresh_pf4_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 79
(assert (>= fresh_pf3_cmp_bit3 0)) ; native 80
(assert (< fresh_pf3_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 81
(assert (>= fresh_pf2_cmp_bit2 0)) ; native 82
(assert (< fresh_pf2_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 83
(assert (>= fresh_pf1_cmp_bit1 0)) ; native 84
(assert (< fresh_pf1_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 85
(assert (>= fresh_pf0_cmp_bit0 0)) ; native 86
(assert (< fresh_pf0_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 87
(assert let153) ; native 88
(assert let151) ; native 89
(assert let149) ; native 90
(assert let147) ; native 91
(assert let145) ; native 92
(assert let143) ; native 93
(assert let141) ; native 94
(assert let139) ; native 95
(assert let137) ; native 96
(assert let104) ; native 97
(assert let102) ; native 98
(assert let100) ; native 99
(assert let98) ; native 100
(assert let96) ; native 101
(assert let94) ; native 102
(assert let92) ; native 103
(assert let90) ; native 104
(assert let88) ; native 105
(assert let45) ; native 106
(assert let42) ; native 107
(assert let39) ; native 108
(assert let36) ; native 109
(assert let33) ; native 110
(assert let30) ; native 111
(assert let27) ; native 112
(assert let23) ; native 113
(assert let20) ; native 114
(assert let17) ; native 115
(assert let14) ; native 116
(assert let11) ; native 117
(assert let8) ; native 118
(assert let5) ; native 119
(assert (not let2)) ; native 120
; algebraic part
(assert (eqmodP1 let152!p let135!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 88
(assert (eqmodP1 let150!p let133!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 89
(assert (eqmodP1 let148!p let131!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 90
(assert (eqmodP1 let146!p let129!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 91
(assert (eqmodP1 let144!p let127!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 92
(assert (eqmodP1 let142!p let125!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 93
(assert (eqmodP1 let140!p let123!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 94
(assert (eqmodP1 let138!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 95
(assert (eqmodP1 let136!p let121!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 96
(assert (eqmodP1 let103!p let86!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 97
(assert (eqmodP1 let101!p let84!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 98
(assert (eqmodP1 let99!p let82!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 99
(assert (eqmodP1 let97!p let80!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 100
(assert (eqmodP1 let95!p let78!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 101
(assert (eqmodP1 let93!p let76!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 102
(assert (eqmodP1 let91!p let74!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 103
(assert (eqmodP1 let89!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 104
(assert (eqmodP1 let87!p let70!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 105
(assert (eqmodP1 let44!p let43!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 106
(assert (eqmodP1 let41!p let40!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 107
(assert (eqmodP1 let38!p let37!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 108
(assert (eqmodP1 let35!p let34!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 109
(assert (eqmodP1 let32!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 110
(assert (eqmodP1 let29!p let28!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 111
(assert (eqmodP1 let26!p let25!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 112
(assert (eqmodP1 let22!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 113
(assert (eqmodP1 let19!p let18!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 114
(assert (eqmodP1 let16!p let15!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 115
(assert (eqmodP1 let13!p let12!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 116
(assert (eqmodP1 let10!p let9!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 117
(assert (eqmodP1 let7!p let6!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 118
(assert (eqmodP1 let4!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 119
(assert (not (eqmodP1 let1!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 120
(check-sat)
(exit)
