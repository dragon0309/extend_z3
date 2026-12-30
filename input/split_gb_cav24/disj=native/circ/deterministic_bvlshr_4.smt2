; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvlshr_4.smt2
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
(define-fun let47 () Int (* let42 let0))
(define-fun let48 () Int (* let39 let3))
(define-fun let49 () Int (* let36 let6))
(define-fun let50 () Int (+ let33 let49 let48 let47))
(define-fun let51 () Int (- let50))
(define-fun let52 () Int (* let50 let6))
(define-fun let53 () Int (+ let52 let51))
(define-fun let54 () Int (* let29 let53))
(define-fun let55 () Int (+ let54 let50))
(define-fun let56 () Int (- let55))
(define-fun let57 () Int (* let55 let3))
(define-fun let58 () Int (+ let57 let56))
(define-fun let59 () Int (* let26 let58))
(define-fun let60 () Int (+ let59 let55))
(define-fun let61 () Int (- let60))
(define-fun let62 () Int 1)
(define-fun let63 () Int (- let20))
(define-fun let64 () Int (+ let63 let62))
(define-fun let65 () Int (- let23))
(define-fun let66 () Int (+ let65 let62))
(define-fun let67 () Int (* let66 let64))
(define-fun let68 () Int (- let67))
(define-fun let69 () Int (+ let68 let62))
(define-fun let70 () Int (* let69 let61))
(define-fun let71 () Int (+ let70 let60))
(define-fun let72 () Int 64)
(define-fun let73 () Int fresh_pf13_shift_bit6)
(define-fun let74 () Int (* let73 let72))
(define-fun let75 () Int 32)
(define-fun let76 () Int fresh_pf12_shift_bit5)
(define-fun let77 () Int (* let76 let75))
(define-fun let78 () Int 16)
(define-fun let79 () Int fresh_pf11_shift_bit4)
(define-fun let80 () Int (* let79 let78))
(define-fun let81 () Int (* let9 let0))
(define-fun let82 () Int (* let7 let3))
(define-fun let83 () Int (* let4 let6))
(define-fun let84 () Int (+ let1 let83 let82 let81 let80 let77 let74))
(define-fun let85 () Bool (= (mod (- let84 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let86 () Int (* let73 let73))
(define-fun let87 () Bool (= (mod (- let86 let73) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let88 () Int (* let76 let76))
(define-fun let89 () Bool (= (mod (- let88 let76) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let90 () Int (* let79 let79))
(define-fun let91 () Bool (= (mod (- let90 let79) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let92 () Int (* let9 let9))
(define-fun let93 () Bool (= (mod (- let92 let9) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let94 () Int (* let7 let7))
(define-fun let95 () Bool (= (mod (- let94 let7) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let96 () Int (* let4 let4))
(define-fun let97 () Bool (= (mod (- let96 let4) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let98 () Int (* let1 let1))
(define-fun let99 () Bool (= (mod (- let98 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let100 () Bool (and let99 let97 let95 let93 let91 let89 let87 let85))
(define-fun let101 () Int (* let43 let0))
(define-fun let102 () Int (* let40 let3))
(define-fun let103 () Int (* let37 let6))
(define-fun let104 () Int (+ let34 let103 let102 let101))
(define-fun let105 () Int (- let104))
(define-fun let106 () Int (* let104 let6))
(define-fun let107 () Int (+ let106 let105))
(define-fun let108 () Int (* let30 let107))
(define-fun let109 () Int (+ let108 let104))
(define-fun let110 () Int (- let109))
(define-fun let111 () Int (* let109 let3))
(define-fun let112 () Int (+ let111 let110))
(define-fun let113 () Int (* let27 let112))
(define-fun let114 () Int (+ let113 let109))
(define-fun let115 () Int (- let114))
(define-fun let116 () Int (- let21))
(define-fun let117 () Int (+ let116 let62))
(define-fun let118 () Int (- let24))
(define-fun let119 () Int (+ let118 let62))
(define-fun let120 () Int (* let119 let117))
(define-fun let121 () Int (- let120))
(define-fun let122 () Int (+ let121 let62))
(define-fun let123 () Int (* let122 let115))
(define-fun let124 () Int (+ let123 let114))
(define-fun let125 () Int fresh_pf6_shift_bit6)
(define-fun let126 () Int (* let125 let72))
(define-fun let127 () Int fresh_pf5_shift_bit5)
(define-fun let128 () Int (* let127 let75))
(define-fun let129 () Int fresh_pf4_shift_bit4)
(define-fun let130 () Int (* let129 let78))
(define-fun let131 () Int (* let17 let0))
(define-fun let132 () Int (* let15 let3))
(define-fun let133 () Int (* let13 let6))
(define-fun let134 () Int (+ let11 let133 let132 let131 let130 let128 let126))
(define-fun let135 () Bool (= (mod (- let134 let124) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let136 () Int (* let125 let125))
(define-fun let137 () Bool (= (mod (- let136 let125) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let138 () Int (* let127 let127))
(define-fun let139 () Bool (= (mod (- let138 let127) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let140 () Int (* let129 let129))
(define-fun let141 () Bool (= (mod (- let140 let129) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let142 () Int (* let17 let17))
(define-fun let143 () Bool (= (mod (- let142 let17) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let144 () Int (* let15 let15))
(define-fun let145 () Bool (= (mod (- let144 let15) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let146 () Int (* let13 let13))
(define-fun let147 () Bool (= (mod (- let146 let13) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let148 () Int (* let11 let11))
(define-fun let149 () Bool (= (mod (- let148 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let150 () Bool (and let149 let147 let145 let143 let141 let139 let137 let135))
(define-fun let151 () Bool (and let150 let100 let46))
(define-fun let152 () Bool (=> let151 let19))
(define-fun let153 () Bool (not let152))
(define-fun let11!p () (Poly Int) (PConst fresh_pf0_shift_bit0))
(define-fun let148!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let13!p () (Poly Int) (PConst fresh_pf1_shift_bit1))
(define-fun let146!p () (Poly Int) (PMul let13!p let13!p))
(define-fun let15!p () (Poly Int) (PConst fresh_pf2_shift_bit2))
(define-fun let144!p () (Poly Int) (PMul let15!p let15!p))
(define-fun let17!p () (Poly Int) (PConst fresh_pf3_shift_bit3))
(define-fun let142!p () (Poly Int) (PMul let17!p let17!p))
(define-fun let129!p () (Poly Int) (PConst fresh_pf4_shift_bit4))
(define-fun let140!p () (Poly Int) (PMul let129!p let129!p))
(define-fun let127!p () (Poly Int) (PConst fresh_pf5_shift_bit5))
(define-fun let138!p () (Poly Int) (PMul let127!p let127!p))
(define-fun let125!p () (Poly Int) (PConst fresh_pf6_shift_bit6))
(define-fun let136!p () (Poly Int) (PMul let125!p let125!p))
(define-fun let6!p () (Poly Int) (PConst 2))
(define-fun let133!p () (Poly Int) (PMul let13!p let6!p))
(define-fun let3!p () (Poly Int) (PConst 4))
(define-fun let132!p () (Poly Int) (PMul let15!p let3!p))
(define-fun let0!p () (Poly Int) (PConst 8))
(define-fun let131!p () (Poly Int) (PMul let17!p let0!p))
(define-fun let78!p () (Poly Int) (PConst 16))
(define-fun let130!p () (Poly Int) (PMul let129!p let78!p))
(define-fun let75!p () (Poly Int) (PConst 32))
(define-fun let128!p () (Poly Int) (PMul let127!p let75!p))
(define-fun let72!p () (Poly Int) (PConst 64))
(define-fun let126!p () (Poly Int) (PMul let125!p let72!p))
(define-fun let134!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let11!p let133!p) let132!p) let131!p) let130!p) let128!p) let126!p))
(define-fun let24!p () (Poly Int) (PConst b_def_1_bit2))
(define-fun let118!p () (Poly Int) (PNeg let24!p))
(define-fun let62!p () (Poly Int) (PConst 1))
(define-fun let119!p () (Poly Int) (PAdd let118!p let62!p))
(define-fun let21!p () (Poly Int) (PConst b_def_1_bit3))
(define-fun let116!p () (Poly Int) (PNeg let21!p))
(define-fun let117!p () (Poly Int) (PAdd let116!p let62!p))
(define-fun let120!p () (Poly Int) (PMul let119!p let117!p))
(define-fun let121!p () (Poly Int) (PNeg let120!p))
(define-fun let122!p () (Poly Int) (PAdd let121!p let62!p))
(define-fun let27!p () (Poly Int) (PConst b_def_1_bit1))
(define-fun let30!p () (Poly Int) (PConst b_def_1_bit0))
(define-fun let34!p () (Poly Int) (PConst a_def_1_bit3))
(define-fun let37!p () (Poly Int) (PConst a_def_1_bit2))
(define-fun let103!p () (Poly Int) (PMul let37!p let6!p))
(define-fun let40!p () (Poly Int) (PConst a_def_1_bit1))
(define-fun let102!p () (Poly Int) (PMul let40!p let3!p))
(define-fun let43!p () (Poly Int) (PConst a_def_1_bit0))
(define-fun let101!p () (Poly Int) (PMul let43!p let0!p))
(define-fun let104!p () (Poly Int) (PAdd (PAdd (PAdd let34!p let103!p) let102!p) let101!p))
(define-fun let106!p () (Poly Int) (PMul let104!p let6!p))
(define-fun let105!p () (Poly Int) (PNeg let104!p))
(define-fun let107!p () (Poly Int) (PAdd let106!p let105!p))
(define-fun let108!p () (Poly Int) (PMul let30!p let107!p))
(define-fun let109!p () (Poly Int) (PAdd let108!p let104!p))
(define-fun let111!p () (Poly Int) (PMul let109!p let3!p))
(define-fun let110!p () (Poly Int) (PNeg let109!p))
(define-fun let112!p () (Poly Int) (PAdd let111!p let110!p))
(define-fun let113!p () (Poly Int) (PMul let27!p let112!p))
(define-fun let114!p () (Poly Int) (PAdd let113!p let109!p))
(define-fun let115!p () (Poly Int) (PNeg let114!p))
(define-fun let123!p () (Poly Int) (PMul let122!p let115!p))
(define-fun let124!p () (Poly Int) (PAdd let123!p let114!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf7_shift_bit0))
(define-fun let98!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let4!p () (Poly Int) (PConst fresh_pf8_shift_bit1))
(define-fun let96!p () (Poly Int) (PMul let4!p let4!p))
(define-fun let7!p () (Poly Int) (PConst fresh_pf9_shift_bit2))
(define-fun let94!p () (Poly Int) (PMul let7!p let7!p))
(define-fun let9!p () (Poly Int) (PConst fresh_pf10_shift_bit3))
(define-fun let92!p () (Poly Int) (PMul let9!p let9!p))
(define-fun let79!p () (Poly Int) (PConst fresh_pf11_shift_bit4))
(define-fun let90!p () (Poly Int) (PMul let79!p let79!p))
(define-fun let76!p () (Poly Int) (PConst fresh_pf12_shift_bit5))
(define-fun let88!p () (Poly Int) (PMul let76!p let76!p))
(define-fun let73!p () (Poly Int) (PConst fresh_pf13_shift_bit6))
(define-fun let86!p () (Poly Int) (PMul let73!p let73!p))
(define-fun let83!p () (Poly Int) (PMul let4!p let6!p))
(define-fun let82!p () (Poly Int) (PMul let7!p let3!p))
(define-fun let81!p () (Poly Int) (PMul let9!p let0!p))
(define-fun let80!p () (Poly Int) (PMul let79!p let78!p))
(define-fun let77!p () (Poly Int) (PMul let76!p let75!p))
(define-fun let74!p () (Poly Int) (PMul let73!p let72!p))
(define-fun let84!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let1!p let83!p) let82!p) let81!p) let80!p) let77!p) let74!p))
(define-fun let23!p () (Poly Int) (PConst b_def_2_bit2))
(define-fun let65!p () (Poly Int) (PNeg let23!p))
(define-fun let66!p () (Poly Int) (PAdd let65!p let62!p))
(define-fun let20!p () (Poly Int) (PConst b_def_2_bit3))
(define-fun let63!p () (Poly Int) (PNeg let20!p))
(define-fun let64!p () (Poly Int) (PAdd let63!p let62!p))
(define-fun let67!p () (Poly Int) (PMul let66!p let64!p))
(define-fun let68!p () (Poly Int) (PNeg let67!p))
(define-fun let69!p () (Poly Int) (PAdd let68!p let62!p))
(define-fun let26!p () (Poly Int) (PConst b_def_2_bit1))
(define-fun let29!p () (Poly Int) (PConst b_def_2_bit0))
(define-fun let33!p () (Poly Int) (PConst a_def_2_bit3))
(define-fun let36!p () (Poly Int) (PConst a_def_2_bit2))
(define-fun let49!p () (Poly Int) (PMul let36!p let6!p))
(define-fun let39!p () (Poly Int) (PConst a_def_2_bit1))
(define-fun let48!p () (Poly Int) (PMul let39!p let3!p))
(define-fun let42!p () (Poly Int) (PConst a_def_2_bit0))
(define-fun let47!p () (Poly Int) (PMul let42!p let0!p))
(define-fun let50!p () (Poly Int) (PAdd (PAdd (PAdd let33!p let49!p) let48!p) let47!p))
(define-fun let52!p () (Poly Int) (PMul let50!p let6!p))
(define-fun let51!p () (Poly Int) (PNeg let50!p))
(define-fun let53!p () (Poly Int) (PAdd let52!p let51!p))
(define-fun let54!p () (Poly Int) (PMul let29!p let53!p))
(define-fun let55!p () (Poly Int) (PAdd let54!p let50!p))
(define-fun let57!p () (Poly Int) (PMul let55!p let3!p))
(define-fun let56!p () (Poly Int) (PNeg let55!p))
(define-fun let58!p () (Poly Int) (PAdd let57!p let56!p))
(define-fun let59!p () (Poly Int) (PMul let26!p let58!p))
(define-fun let60!p () (Poly Int) (PAdd let59!p let55!p))
(define-fun let61!p () (Poly Int) (PNeg let60!p))
(define-fun let70!p () (Poly Int) (PMul let69!p let61!p))
(define-fun let71!p () (Poly Int) (PAdd let70!p let60!p))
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
(assert let149) ; native 60
(assert let147) ; native 61
(assert let145) ; native 62
(assert let143) ; native 63
(assert let141) ; native 64
(assert let139) ; native 65
(assert let137) ; native 66
(assert let135) ; native 67
(assert let99) ; native 68
(assert let97) ; native 69
(assert let95) ; native 70
(assert let93) ; native 71
(assert let91) ; native 72
(assert let89) ; native 73
(assert let87) ; native 74
(assert let85) ; native 75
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
(assert (eqmodP1 let148!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 60
(assert (eqmodP1 let146!p let13!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 61
(assert (eqmodP1 let144!p let15!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 62
(assert (eqmodP1 let142!p let17!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 63
(assert (eqmodP1 let140!p let129!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 64
(assert (eqmodP1 let138!p let127!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 65
(assert (eqmodP1 let136!p let125!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 66
(assert (eqmodP1 let134!p let124!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 67
(assert (eqmodP1 let98!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 68
(assert (eqmodP1 let96!p let4!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 69
(assert (eqmodP1 let94!p let7!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 70
(assert (eqmodP1 let92!p let9!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 71
(assert (eqmodP1 let90!p let79!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 72
(assert (eqmodP1 let88!p let76!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 73
(assert (eqmodP1 let86!p let73!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 74
(assert (eqmodP1 let84!p let71!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 75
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
