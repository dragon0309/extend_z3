; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvashr_4.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 24/24/24/24 disj 0/0/0/0 neg 1/1/1/1 other 60/0/60/0; selectors 0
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
(declare-fun fresh_pf7_shift_bit0 () Int)
(declare-fun fresh_pf8_shift_bit1 () Int)
(declare-fun fresh_pf9_shift_bit2 () Int)
(declare-fun fresh_pf10_shift_bit3 () Int)
(declare-fun fresh_pf0_shift_bit0 () Int)
(declare-fun fresh_pf1_shift_bit1 () Int)
(declare-fun fresh_pf2_shift_bit2 () Int)
(declare-fun fresh_pf3_shift_bit3 () Int)
(declare-fun b_def_2_bit3 () Int)
(declare-fun b_def_1_bit3 () Int)
(declare-fun b_def_2_bit2 () Int)
(declare-fun b_def_1_bit2 () Int)
(declare-fun b_def_2_bit1 () Int)
(declare-fun b_def_1_bit1 () Int)
(declare-fun b_def_2_bit0 () Int)
(declare-fun b_def_1_bit0 () Int)
(declare-fun a_def_2_bit3 () Int)
(declare-fun a_def_1_bit3 () Int)
(declare-fun a_def_2_bit2 () Int)
(declare-fun a_def_1_bit2 () Int)
(declare-fun a_def_2_bit1 () Int)
(declare-fun a_def_1_bit1 () Int)
(declare-fun a_def_2_bit0 () Int)
(declare-fun a_def_1_bit0 () Int)
(declare-fun fresh_pf13_shift_bit6 () Int)
(declare-fun fresh_pf12_shift_bit5 () Int)
(declare-fun fresh_pf11_shift_bit4 () Int)
(declare-fun fresh_pf6_shift_bit6 () Int)
(declare-fun fresh_pf5_shift_bit5 () Int)
(declare-fun fresh_pf4_shift_bit4 () Int)
(define-fun let0 () Int 8)
(define-fun let1 () Int fresh_pf7_shift_bit0)
(define-fun let2 () Int (* let1 let0))
(define-fun let3 () Int 4)
(define-fun let4 () Int fresh_pf8_shift_bit1)
(define-fun let5 () Int (* let4 let3))
(define-fun let6 () Int 2)
(define-fun let7 () Int fresh_pf9_shift_bit2)
(define-fun let8 () Int (* let7 let6))
(define-fun let9 () Int fresh_pf10_shift_bit3)
(define-fun let10 () Int (+ let9 let8 let5 let2))
(define-fun let11 () Int fresh_pf0_shift_bit0)
(define-fun let12 () Int (* let11 let0))
(define-fun let13 () Int fresh_pf1_shift_bit1)
(define-fun let14 () Int (* let13 let3))
(define-fun let15 () Int fresh_pf2_shift_bit2)
(define-fun let16 () Int (* let15 let6))
(define-fun let17 () Int fresh_pf3_shift_bit3)
(define-fun let18 () Int (+ let17 let16 let14 let12))
(define-fun let19 () Bool (= (mod (- let18 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let20 () Int b_def_2_bit3)
(define-fun let21 () Int b_def_1_bit3)
(define-fun let22 () Bool (= (mod (- let21 let20) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let23 () Int b_def_2_bit2)
(define-fun let24 () Int b_def_1_bit2)
(define-fun let25 () Bool (= (mod (- let24 let23) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Int b_def_2_bit1)
(define-fun let27 () Int b_def_1_bit1)
(define-fun let28 () Bool (= (mod (- let27 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let29 () Int b_def_2_bit0)
(define-fun let30 () Int b_def_1_bit0)
(define-fun let31 () Bool (= (mod (- let30 let29) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let32 () Bool (and let31 let28 let25 let22))
(define-fun let33 () Int a_def_2_bit3)
(define-fun let34 () Int a_def_1_bit3)
(define-fun let35 () Bool (= (mod (- let34 let33) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let36 () Int a_def_2_bit2)
(define-fun let37 () Int a_def_1_bit2)
(define-fun let38 () Bool (= (mod (- let37 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let39 () Int a_def_2_bit1)
(define-fun let40 () Int a_def_1_bit1)
(define-fun let41 () Bool (= (mod (- let40 let39) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let42 () Int a_def_2_bit0)
(define-fun let43 () Int a_def_1_bit0)
(define-fun let44 () Bool (= (mod (- let43 let42) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let45 () Bool (and let44 let41 let38 let35))
(define-fun let46 () Bool (and let45 let32))
(define-fun let47 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let48 () Int (- let33))
(define-fun let49 () Int (* let33 let6))
(define-fun let50 () Int (+ let49 let48))
(define-fun let51 () Int (* let29 let50))
(define-fun let52 () Int (+ let51 let33))
(define-fun let53 () Int (- let52))
(define-fun let54 () Int (* let52 let3))
(define-fun let55 () Int (+ let54 let53))
(define-fun let56 () Int (* let26 let55))
(define-fun let57 () Int (+ let56 let52))
(define-fun let58 () Int (+ let57 let47))
(define-fun let59 () Int (* let33 let58))
(define-fun let60 () Int (* let42 let0))
(define-fun let61 () Int (* let39 let3))
(define-fun let62 () Int (* let36 let6))
(define-fun let63 () Int (+ let33 let62 let61 let60))
(define-fun let64 () Int (- let63))
(define-fun let65 () Int (* let63 let6))
(define-fun let66 () Int (+ let65 let64))
(define-fun let67 () Int (* let29 let66))
(define-fun let68 () Int (+ let67 let63))
(define-fun let69 () Int (- let68))
(define-fun let70 () Int (* let68 let3))
(define-fun let71 () Int (+ let70 let69))
(define-fun let72 () Int (* let26 let71))
(define-fun let73 () Int (+ let72 let68))
(define-fun let74 () Int (+ let73 let59))
(define-fun let75 () Int (- let74))
(define-fun let76 () Int 15)
(define-fun let77 () Int (* let33 let76))
(define-fun let78 () Int (+ let77 let75))
(define-fun let79 () Int 1)
(define-fun let80 () Int (- let20))
(define-fun let81 () Int (+ let80 let79))
(define-fun let82 () Int (- let23))
(define-fun let83 () Int (+ let82 let79))
(define-fun let84 () Int (* let83 let81))
(define-fun let85 () Int (- let84))
(define-fun let86 () Int (+ let85 let79))
(define-fun let87 () Int (* let86 let78))
(define-fun let88 () Int (+ let87 let74))
(define-fun let89 () Int 64)
(define-fun let90 () Int fresh_pf13_shift_bit6)
(define-fun let91 () Int (* let90 let89))
(define-fun let92 () Int 32)
(define-fun let93 () Int fresh_pf12_shift_bit5)
(define-fun let94 () Int (* let93 let92))
(define-fun let95 () Int 16)
(define-fun let96 () Int fresh_pf11_shift_bit4)
(define-fun let97 () Int (* let96 let95))
(define-fun let98 () Int (* let9 let0))
(define-fun let99 () Int (* let7 let3))
(define-fun let100 () Int (* let4 let6))
(define-fun let101 () Int (+ let1 let100 let99 let98 let97 let94 let91))
(define-fun let102 () Bool (= (mod (- let101 let88) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let103 () Int (* let90 let90))
(define-fun let104 () Bool (= (mod (- let103 let90) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let105 () Int (* let93 let93))
(define-fun let106 () Bool (= (mod (- let105 let93) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let107 () Int (* let96 let96))
(define-fun let108 () Bool (= (mod (- let107 let96) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let109 () Int (* let9 let9))
(define-fun let110 () Bool (= (mod (- let109 let9) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let111 () Int (* let7 let7))
(define-fun let112 () Bool (= (mod (- let111 let7) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let113 () Int (* let4 let4))
(define-fun let114 () Bool (= (mod (- let113 let4) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let115 () Int (* let1 let1))
(define-fun let116 () Bool (= (mod (- let115 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let117 () Bool (and let116 let114 let112 let110 let108 let106 let104 let102))
(define-fun let118 () Int (- let34))
(define-fun let119 () Int (* let34 let6))
(define-fun let120 () Int (+ let119 let118))
(define-fun let121 () Int (* let30 let120))
(define-fun let122 () Int (+ let121 let34))
(define-fun let123 () Int (- let122))
(define-fun let124 () Int (* let122 let3))
(define-fun let125 () Int (+ let124 let123))
(define-fun let126 () Int (* let27 let125))
(define-fun let127 () Int (+ let126 let122))
(define-fun let128 () Int (+ let127 let47))
(define-fun let129 () Int (* let34 let128))
(define-fun let130 () Int (* let43 let0))
(define-fun let131 () Int (* let40 let3))
(define-fun let132 () Int (* let37 let6))
(define-fun let133 () Int (+ let34 let132 let131 let130))
(define-fun let134 () Int (- let133))
(define-fun let135 () Int (* let133 let6))
(define-fun let136 () Int (+ let135 let134))
(define-fun let137 () Int (* let30 let136))
(define-fun let138 () Int (+ let137 let133))
(define-fun let139 () Int (- let138))
(define-fun let140 () Int (* let138 let3))
(define-fun let141 () Int (+ let140 let139))
(define-fun let142 () Int (* let27 let141))
(define-fun let143 () Int (+ let142 let138))
(define-fun let144 () Int (+ let143 let129))
(define-fun let145 () Int (- let144))
(define-fun let146 () Int (* let34 let76))
(define-fun let147 () Int (+ let146 let145))
(define-fun let148 () Int (- let21))
(define-fun let149 () Int (+ let148 let79))
(define-fun let150 () Int (- let24))
(define-fun let151 () Int (+ let150 let79))
(define-fun let152 () Int (* let151 let149))
(define-fun let153 () Int (- let152))
(define-fun let154 () Int (+ let153 let79))
(define-fun let155 () Int (* let154 let147))
(define-fun let156 () Int (+ let155 let144))
(define-fun let157 () Int fresh_pf6_shift_bit6)
(define-fun let158 () Int (* let157 let89))
(define-fun let159 () Int fresh_pf5_shift_bit5)
(define-fun let160 () Int (* let159 let92))
(define-fun let161 () Int fresh_pf4_shift_bit4)
(define-fun let162 () Int (* let161 let95))
(define-fun let163 () Int (* let17 let0))
(define-fun let164 () Int (* let15 let3))
(define-fun let165 () Int (* let13 let6))
(define-fun let166 () Int (+ let11 let165 let164 let163 let162 let160 let158))
(define-fun let167 () Bool (= (mod (- let166 let156) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let168 () Int (* let157 let157))
(define-fun let169 () Bool (= (mod (- let168 let157) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let170 () Int (* let159 let159))
(define-fun let171 () Bool (= (mod (- let170 let159) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let172 () Int (* let161 let161))
(define-fun let173 () Bool (= (mod (- let172 let161) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let174 () Int (* let17 let17))
(define-fun let175 () Bool (= (mod (- let174 let17) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let176 () Int (* let15 let15))
(define-fun let177 () Bool (= (mod (- let176 let15) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let178 () Int (* let13 let13))
(define-fun let179 () Bool (= (mod (- let178 let13) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let180 () Int (* let11 let11))
(define-fun let181 () Bool (= (mod (- let180 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let182 () Bool (and let181 let179 let177 let175 let173 let171 let169 let167))
(define-fun let183 () Bool (and let182 let117 let46))
(define-fun let184 () Bool (=> let183 let19))
(define-fun let185 () Bool (not let184))
(define-fun let11!p () (Poly Int) (PConst fresh_pf0_shift_bit0))
(define-fun let180!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let13!p () (Poly Int) (PConst fresh_pf1_shift_bit1))
(define-fun let178!p () (Poly Int) (PMul let13!p let13!p))
(define-fun let15!p () (Poly Int) (PConst fresh_pf2_shift_bit2))
(define-fun let176!p () (Poly Int) (PMul let15!p let15!p))
(define-fun let17!p () (Poly Int) (PConst fresh_pf3_shift_bit3))
(define-fun let174!p () (Poly Int) (PMul let17!p let17!p))
(define-fun let161!p () (Poly Int) (PConst fresh_pf4_shift_bit4))
(define-fun let172!p () (Poly Int) (PMul let161!p let161!p))
(define-fun let159!p () (Poly Int) (PConst fresh_pf5_shift_bit5))
(define-fun let170!p () (Poly Int) (PMul let159!p let159!p))
(define-fun let157!p () (Poly Int) (PConst fresh_pf6_shift_bit6))
(define-fun let168!p () (Poly Int) (PMul let157!p let157!p))
(define-fun let6!p () (Poly Int) (PConst 2))
(define-fun let165!p () (Poly Int) (PMul let13!p let6!p))
(define-fun let3!p () (Poly Int) (PConst 4))
(define-fun let164!p () (Poly Int) (PMul let15!p let3!p))
(define-fun let0!p () (Poly Int) (PConst 8))
(define-fun let163!p () (Poly Int) (PMul let17!p let0!p))
(define-fun let95!p () (Poly Int) (PConst 16))
(define-fun let162!p () (Poly Int) (PMul let161!p let95!p))
(define-fun let92!p () (Poly Int) (PConst 32))
(define-fun let160!p () (Poly Int) (PMul let159!p let92!p))
(define-fun let89!p () (Poly Int) (PConst 64))
(define-fun let158!p () (Poly Int) (PMul let157!p let89!p))
(define-fun let166!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let11!p let165!p) let164!p) let163!p) let162!p) let160!p) let158!p))
(define-fun let24!p () (Poly Int) (PConst b_def_1_bit2))
(define-fun let150!p () (Poly Int) (PNeg let24!p))
(define-fun let79!p () (Poly Int) (PConst 1))
(define-fun let151!p () (Poly Int) (PAdd let150!p let79!p))
(define-fun let21!p () (Poly Int) (PConst b_def_1_bit3))
(define-fun let148!p () (Poly Int) (PNeg let21!p))
(define-fun let149!p () (Poly Int) (PAdd let148!p let79!p))
(define-fun let152!p () (Poly Int) (PMul let151!p let149!p))
(define-fun let153!p () (Poly Int) (PNeg let152!p))
(define-fun let154!p () (Poly Int) (PAdd let153!p let79!p))
(define-fun let34!p () (Poly Int) (PConst a_def_1_bit3))
(define-fun let76!p () (Poly Int) (PConst 15))
(define-fun let146!p () (Poly Int) (PMul let34!p let76!p))
(define-fun let27!p () (Poly Int) (PConst b_def_1_bit1))
(define-fun let30!p () (Poly Int) (PConst b_def_1_bit0))
(define-fun let37!p () (Poly Int) (PConst a_def_1_bit2))
(define-fun let132!p () (Poly Int) (PMul let37!p let6!p))
(define-fun let40!p () (Poly Int) (PConst a_def_1_bit1))
(define-fun let131!p () (Poly Int) (PMul let40!p let3!p))
(define-fun let43!p () (Poly Int) (PConst a_def_1_bit0))
(define-fun let130!p () (Poly Int) (PMul let43!p let0!p))
(define-fun let133!p () (Poly Int) (PAdd (PAdd (PAdd let34!p let132!p) let131!p) let130!p))
(define-fun let135!p () (Poly Int) (PMul let133!p let6!p))
(define-fun let134!p () (Poly Int) (PNeg let133!p))
(define-fun let136!p () (Poly Int) (PAdd let135!p let134!p))
(define-fun let137!p () (Poly Int) (PMul let30!p let136!p))
(define-fun let138!p () (Poly Int) (PAdd let137!p let133!p))
(define-fun let140!p () (Poly Int) (PMul let138!p let3!p))
(define-fun let139!p () (Poly Int) (PNeg let138!p))
(define-fun let141!p () (Poly Int) (PAdd let140!p let139!p))
(define-fun let142!p () (Poly Int) (PMul let27!p let141!p))
(define-fun let143!p () (Poly Int) (PAdd let142!p let138!p))
(define-fun let119!p () (Poly Int) (PMul let34!p let6!p))
(define-fun let118!p () (Poly Int) (PNeg let34!p))
(define-fun let120!p () (Poly Int) (PAdd let119!p let118!p))
(define-fun let121!p () (Poly Int) (PMul let30!p let120!p))
(define-fun let122!p () (Poly Int) (PAdd let121!p let34!p))
(define-fun let124!p () (Poly Int) (PMul let122!p let3!p))
(define-fun let123!p () (Poly Int) (PNeg let122!p))
(define-fun let125!p () (Poly Int) (PAdd let124!p let123!p))
(define-fun let126!p () (Poly Int) (PMul let27!p let125!p))
(define-fun let127!p () (Poly Int) (PAdd let126!p let122!p))
(define-fun let47!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let128!p () (Poly Int) (PAdd let127!p let47!p))
(define-fun let129!p () (Poly Int) (PMul let34!p let128!p))
(define-fun let144!p () (Poly Int) (PAdd let143!p let129!p))
(define-fun let145!p () (Poly Int) (PNeg let144!p))
(define-fun let147!p () (Poly Int) (PAdd let146!p let145!p))
(define-fun let155!p () (Poly Int) (PMul let154!p let147!p))
(define-fun let156!p () (Poly Int) (PAdd let155!p let144!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf7_shift_bit0))
(define-fun let115!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let4!p () (Poly Int) (PConst fresh_pf8_shift_bit1))
(define-fun let113!p () (Poly Int) (PMul let4!p let4!p))
(define-fun let7!p () (Poly Int) (PConst fresh_pf9_shift_bit2))
(define-fun let111!p () (Poly Int) (PMul let7!p let7!p))
(define-fun let9!p () (Poly Int) (PConst fresh_pf10_shift_bit3))
(define-fun let109!p () (Poly Int) (PMul let9!p let9!p))
(define-fun let96!p () (Poly Int) (PConst fresh_pf11_shift_bit4))
(define-fun let107!p () (Poly Int) (PMul let96!p let96!p))
(define-fun let93!p () (Poly Int) (PConst fresh_pf12_shift_bit5))
(define-fun let105!p () (Poly Int) (PMul let93!p let93!p))
(define-fun let90!p () (Poly Int) (PConst fresh_pf13_shift_bit6))
(define-fun let103!p () (Poly Int) (PMul let90!p let90!p))
(define-fun let100!p () (Poly Int) (PMul let4!p let6!p))
(define-fun let99!p () (Poly Int) (PMul let7!p let3!p))
(define-fun let98!p () (Poly Int) (PMul let9!p let0!p))
(define-fun let97!p () (Poly Int) (PMul let96!p let95!p))
(define-fun let94!p () (Poly Int) (PMul let93!p let92!p))
(define-fun let91!p () (Poly Int) (PMul let90!p let89!p))
(define-fun let101!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let1!p let100!p) let99!p) let98!p) let97!p) let94!p) let91!p))
(define-fun let23!p () (Poly Int) (PConst b_def_2_bit2))
(define-fun let82!p () (Poly Int) (PNeg let23!p))
(define-fun let83!p () (Poly Int) (PAdd let82!p let79!p))
(define-fun let20!p () (Poly Int) (PConst b_def_2_bit3))
(define-fun let80!p () (Poly Int) (PNeg let20!p))
(define-fun let81!p () (Poly Int) (PAdd let80!p let79!p))
(define-fun let84!p () (Poly Int) (PMul let83!p let81!p))
(define-fun let85!p () (Poly Int) (PNeg let84!p))
(define-fun let86!p () (Poly Int) (PAdd let85!p let79!p))
(define-fun let33!p () (Poly Int) (PConst a_def_2_bit3))
(define-fun let77!p () (Poly Int) (PMul let33!p let76!p))
(define-fun let26!p () (Poly Int) (PConst b_def_2_bit1))
(define-fun let29!p () (Poly Int) (PConst b_def_2_bit0))
(define-fun let36!p () (Poly Int) (PConst a_def_2_bit2))
(define-fun let62!p () (Poly Int) (PMul let36!p let6!p))
(define-fun let39!p () (Poly Int) (PConst a_def_2_bit1))
(define-fun let61!p () (Poly Int) (PMul let39!p let3!p))
(define-fun let42!p () (Poly Int) (PConst a_def_2_bit0))
(define-fun let60!p () (Poly Int) (PMul let42!p let0!p))
(define-fun let63!p () (Poly Int) (PAdd (PAdd (PAdd let33!p let62!p) let61!p) let60!p))
(define-fun let65!p () (Poly Int) (PMul let63!p let6!p))
(define-fun let64!p () (Poly Int) (PNeg let63!p))
(define-fun let66!p () (Poly Int) (PAdd let65!p let64!p))
(define-fun let67!p () (Poly Int) (PMul let29!p let66!p))
(define-fun let68!p () (Poly Int) (PAdd let67!p let63!p))
(define-fun let70!p () (Poly Int) (PMul let68!p let3!p))
(define-fun let69!p () (Poly Int) (PNeg let68!p))
(define-fun let71!p () (Poly Int) (PAdd let70!p let69!p))
(define-fun let72!p () (Poly Int) (PMul let26!p let71!p))
(define-fun let73!p () (Poly Int) (PAdd let72!p let68!p))
(define-fun let49!p () (Poly Int) (PMul let33!p let6!p))
(define-fun let48!p () (Poly Int) (PNeg let33!p))
(define-fun let50!p () (Poly Int) (PAdd let49!p let48!p))
(define-fun let51!p () (Poly Int) (PMul let29!p let50!p))
(define-fun let52!p () (Poly Int) (PAdd let51!p let33!p))
(define-fun let54!p () (Poly Int) (PMul let52!p let3!p))
(define-fun let53!p () (Poly Int) (PNeg let52!p))
(define-fun let55!p () (Poly Int) (PAdd let54!p let53!p))
(define-fun let56!p () (Poly Int) (PMul let26!p let55!p))
(define-fun let57!p () (Poly Int) (PAdd let56!p let52!p))
(define-fun let58!p () (Poly Int) (PAdd let57!p let47!p))
(define-fun let59!p () (Poly Int) (PMul let33!p let58!p))
(define-fun let74!p () (Poly Int) (PAdd let73!p let59!p))
(define-fun let75!p () (Poly Int) (PNeg let74!p))
(define-fun let78!p () (Poly Int) (PAdd let77!p let75!p))
(define-fun let87!p () (Poly Int) (PMul let86!p let78!p))
(define-fun let88!p () (Poly Int) (PAdd let87!p let74!p))
(define-fun let16!p () (Poly Int) (PMul let15!p let6!p))
(define-fun let14!p () (Poly Int) (PMul let13!p let3!p))
(define-fun let12!p () (Poly Int) (PMul let11!p let0!p))
(define-fun let18!p () (Poly Int) (PAdd (PAdd (PAdd let17!p let16!p) let14!p) let12!p))
(define-fun let8!p () (Poly Int) (PMul let7!p let6!p))
(define-fun let5!p () (Poly Int) (PMul let4!p let3!p))
(define-fun let2!p () (Poly Int) (PMul let1!p let0!p))
(define-fun let10!p () (Poly Int) (PAdd (PAdd (PAdd let9!p let8!p) let5!p) let2!p))
; native part
(assert (>= fresh_pf7_shift_bit0 0)) ; native 0
(assert (< fresh_pf7_shift_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf8_shift_bit1 0)) ; native 2
(assert (< fresh_pf8_shift_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf9_shift_bit2 0)) ; native 4
(assert (< fresh_pf9_shift_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf10_shift_bit3 0)) ; native 6
(assert (< fresh_pf10_shift_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf0_shift_bit0 0)) ; native 8
(assert (< fresh_pf0_shift_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf1_shift_bit1 0)) ; native 10
(assert (< fresh_pf1_shift_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf2_shift_bit2 0)) ; native 12
(assert (< fresh_pf2_shift_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf3_shift_bit3 0)) ; native 14
(assert (< fresh_pf3_shift_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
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
(assert (>= a_def_2_bit3 0)) ; native 32
(assert (< a_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= a_def_1_bit3 0)) ; native 34
(assert (< a_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= a_def_2_bit2 0)) ; native 36
(assert (< a_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= a_def_1_bit2 0)) ; native 38
(assert (< a_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= a_def_2_bit1 0)) ; native 40
(assert (< a_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= a_def_1_bit1 0)) ; native 42
(assert (< a_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= a_def_2_bit0 0)) ; native 44
(assert (< a_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= a_def_1_bit0 0)) ; native 46
(assert (< a_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= fresh_pf13_shift_bit6 0)) ; native 48
(assert (< fresh_pf13_shift_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= fresh_pf12_shift_bit5 0)) ; native 50
(assert (< fresh_pf12_shift_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= fresh_pf11_shift_bit4 0)) ; native 52
(assert (< fresh_pf11_shift_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= fresh_pf6_shift_bit6 0)) ; native 54
(assert (< fresh_pf6_shift_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= fresh_pf5_shift_bit5 0)) ; native 56
(assert (< fresh_pf5_shift_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= fresh_pf4_shift_bit4 0)) ; native 58
(assert (< fresh_pf4_shift_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert let181) ; native 60
(assert let179) ; native 61
(assert let177) ; native 62
(assert let175) ; native 63
(assert let173) ; native 64
(assert let171) ; native 65
(assert let169) ; native 66
(assert let167) ; native 67
(assert let116) ; native 68
(assert let114) ; native 69
(assert let112) ; native 70
(assert let110) ; native 71
(assert let108) ; native 72
(assert let106) ; native 73
(assert let104) ; native 74
(assert let102) ; native 75
(assert let44) ; native 76
(assert let41) ; native 77
(assert let38) ; native 78
(assert let35) ; native 79
(assert let31) ; native 80
(assert let28) ; native 81
(assert let25) ; native 82
(assert let22) ; native 83
(assert (not let19)) ; native 84
; algebraic part
(assert (eqmodP1 let180!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 60
(assert (eqmodP1 let178!p let13!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 61
(assert (eqmodP1 let176!p let15!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 62
(assert (eqmodP1 let174!p let17!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 63
(assert (eqmodP1 let172!p let161!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 64
(assert (eqmodP1 let170!p let159!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 65
(assert (eqmodP1 let168!p let157!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 66
(assert (eqmodP1 let166!p let156!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 67
(assert (eqmodP1 let115!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 68
(assert (eqmodP1 let113!p let4!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 69
(assert (eqmodP1 let111!p let7!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 70
(assert (eqmodP1 let109!p let9!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 71
(assert (eqmodP1 let107!p let96!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 72
(assert (eqmodP1 let105!p let93!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 73
(assert (eqmodP1 let103!p let90!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 74
(assert (eqmodP1 let101!p let88!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 75
(assert (eqmodP1 let43!p let42!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 76
(assert (eqmodP1 let40!p let39!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 77
(assert (eqmodP1 let37!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 78
(assert (eqmodP1 let34!p let33!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 79
(assert (eqmodP1 let30!p let29!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 80
(assert (eqmodP1 let27!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 81
(assert (eqmodP1 let24!p let23!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 82
(assert (eqmodP1 let21!p let20!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 83
(assert (not (eqmodP1 let18!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 84
(check-sat)
(exit)
