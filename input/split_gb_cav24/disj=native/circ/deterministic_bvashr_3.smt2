; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvashr_3.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 20/20/20/20 disj 0/0/0/0 neg 1/1/1/1 other 48/0/48/0; selectors 0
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
(declare-fun fresh_pf6_shift_bit0 () Int)
(declare-fun fresh_pf7_shift_bit1 () Int)
(declare-fun fresh_pf8_shift_bit2 () Int)
(declare-fun fresh_pf0_shift_bit0 () Int)
(declare-fun fresh_pf1_shift_bit1 () Int)
(declare-fun fresh_pf2_shift_bit2 () Int)
(declare-fun b_def_2_bit2 () Int)
(declare-fun b_def_1_bit2 () Int)
(declare-fun b_def_2_bit1 () Int)
(declare-fun b_def_1_bit1 () Int)
(declare-fun b_def_2_bit0 () Int)
(declare-fun b_def_1_bit0 () Int)
(declare-fun a_def_2_bit2 () Int)
(declare-fun a_def_1_bit2 () Int)
(declare-fun a_def_2_bit1 () Int)
(declare-fun a_def_1_bit1 () Int)
(declare-fun a_def_2_bit0 () Int)
(declare-fun a_def_1_bit0 () Int)
(declare-fun fresh_pf11_shift_bit5 () Int)
(declare-fun fresh_pf10_shift_bit4 () Int)
(declare-fun fresh_pf9_shift_bit3 () Int)
(declare-fun fresh_pf5_shift_bit5 () Int)
(declare-fun fresh_pf4_shift_bit4 () Int)
(declare-fun fresh_pf3_shift_bit3 () Int)
(define-fun let0 () Int 4)
(define-fun let1 () Int fresh_pf6_shift_bit0)
(define-fun let2 () Int (* let1 let0))
(define-fun let3 () Int 2)
(define-fun let4 () Int fresh_pf7_shift_bit1)
(define-fun let5 () Int (* let4 let3))
(define-fun let6 () Int fresh_pf8_shift_bit2)
(define-fun let7 () Int (+ let6 let5 let2))
(define-fun let8 () Int fresh_pf0_shift_bit0)
(define-fun let9 () Int (* let8 let0))
(define-fun let10 () Int fresh_pf1_shift_bit1)
(define-fun let11 () Int (* let10 let3))
(define-fun let12 () Int fresh_pf2_shift_bit2)
(define-fun let13 () Int (+ let12 let11 let9))
(define-fun let14 () Bool (= (mod (- let13 let7) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let15 () Int b_def_2_bit2)
(define-fun let16 () Int b_def_1_bit2)
(define-fun let17 () Bool (= (mod (- let16 let15) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let18 () Int b_def_2_bit1)
(define-fun let19 () Int b_def_1_bit1)
(define-fun let20 () Bool (= (mod (- let19 let18) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int b_def_2_bit0)
(define-fun let22 () Int b_def_1_bit0)
(define-fun let23 () Bool (= (mod (- let22 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let24 () Bool (and let23 let20 let17))
(define-fun let25 () Int a_def_2_bit2)
(define-fun let26 () Int a_def_1_bit2)
(define-fun let27 () Bool (= (mod (- let26 let25) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let28 () Int a_def_2_bit1)
(define-fun let29 () Int a_def_1_bit1)
(define-fun let30 () Bool (= (mod (- let29 let28) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Int a_def_2_bit0)
(define-fun let32 () Int a_def_1_bit0)
(define-fun let33 () Bool (= (mod (- let32 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let34 () Bool (and let33 let30 let27))
(define-fun let35 () Bool (and let34 let24))
(define-fun let36 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let37 () Int (- let25))
(define-fun let38 () Int (* let25 let3))
(define-fun let39 () Int (+ let38 let37))
(define-fun let40 () Int (* let21 let39))
(define-fun let41 () Int (+ let40 let25))
(define-fun let42 () Int (- let41))
(define-fun let43 () Int (* let41 let0))
(define-fun let44 () Int (+ let43 let42))
(define-fun let45 () Int (* let18 let44))
(define-fun let46 () Int (+ let45 let41))
(define-fun let47 () Int (+ let46 let36))
(define-fun let48 () Int (* let25 let47))
(define-fun let49 () Int (* let31 let0))
(define-fun let50 () Int (* let28 let3))
(define-fun let51 () Int (+ let25 let50 let49))
(define-fun let52 () Int (- let51))
(define-fun let53 () Int (* let51 let3))
(define-fun let54 () Int (+ let53 let52))
(define-fun let55 () Int (* let21 let54))
(define-fun let56 () Int (+ let55 let51))
(define-fun let57 () Int (- let56))
(define-fun let58 () Int (* let56 let0))
(define-fun let59 () Int (+ let58 let57))
(define-fun let60 () Int (* let18 let59))
(define-fun let61 () Int (+ let60 let56))
(define-fun let62 () Int (+ let61 let48))
(define-fun let63 () Int (- let62))
(define-fun let64 () Int 7)
(define-fun let65 () Int (* let25 let64))
(define-fun let66 () Int (+ let65 let63))
(define-fun let67 () Int (* let15 let66))
(define-fun let68 () Int (+ let67 let62))
(define-fun let69 () Int 32)
(define-fun let70 () Int fresh_pf11_shift_bit5)
(define-fun let71 () Int (* let70 let69))
(define-fun let72 () Int 16)
(define-fun let73 () Int fresh_pf10_shift_bit4)
(define-fun let74 () Int (* let73 let72))
(define-fun let75 () Int 8)
(define-fun let76 () Int fresh_pf9_shift_bit3)
(define-fun let77 () Int (* let76 let75))
(define-fun let78 () Int (* let6 let0))
(define-fun let79 () Int (+ let1 let5 let78 let77 let74 let71))
(define-fun let80 () Bool (= (mod (- let79 let68) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let81 () Int (* let70 let70))
(define-fun let82 () Bool (= (mod (- let81 let70) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let83 () Int (* let73 let73))
(define-fun let84 () Bool (= (mod (- let83 let73) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let85 () Int (* let76 let76))
(define-fun let86 () Bool (= (mod (- let85 let76) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let87 () Int (* let6 let6))
(define-fun let88 () Bool (= (mod (- let87 let6) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let89 () Int (* let4 let4))
(define-fun let90 () Bool (= (mod (- let89 let4) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let91 () Int (* let1 let1))
(define-fun let92 () Bool (= (mod (- let91 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let93 () Bool (and let92 let90 let88 let86 let84 let82 let80))
(define-fun let94 () Int (- let26))
(define-fun let95 () Int (* let26 let3))
(define-fun let96 () Int (+ let95 let94))
(define-fun let97 () Int (* let22 let96))
(define-fun let98 () Int (+ let97 let26))
(define-fun let99 () Int (- let98))
(define-fun let100 () Int (* let98 let0))
(define-fun let101 () Int (+ let100 let99))
(define-fun let102 () Int (* let19 let101))
(define-fun let103 () Int (+ let102 let98))
(define-fun let104 () Int (+ let103 let36))
(define-fun let105 () Int (* let26 let104))
(define-fun let106 () Int (* let32 let0))
(define-fun let107 () Int (* let29 let3))
(define-fun let108 () Int (+ let26 let107 let106))
(define-fun let109 () Int (- let108))
(define-fun let110 () Int (* let108 let3))
(define-fun let111 () Int (+ let110 let109))
(define-fun let112 () Int (* let22 let111))
(define-fun let113 () Int (+ let112 let108))
(define-fun let114 () Int (- let113))
(define-fun let115 () Int (* let113 let0))
(define-fun let116 () Int (+ let115 let114))
(define-fun let117 () Int (* let19 let116))
(define-fun let118 () Int (+ let117 let113))
(define-fun let119 () Int (+ let118 let105))
(define-fun let120 () Int (- let119))
(define-fun let121 () Int (* let26 let64))
(define-fun let122 () Int (+ let121 let120))
(define-fun let123 () Int (* let16 let122))
(define-fun let124 () Int (+ let123 let119))
(define-fun let125 () Int fresh_pf5_shift_bit5)
(define-fun let126 () Int (* let125 let69))
(define-fun let127 () Int fresh_pf4_shift_bit4)
(define-fun let128 () Int (* let127 let72))
(define-fun let129 () Int fresh_pf3_shift_bit3)
(define-fun let130 () Int (* let129 let75))
(define-fun let131 () Int (* let12 let0))
(define-fun let132 () Int (+ let8 let11 let131 let130 let128 let126))
(define-fun let133 () Bool (= (mod (- let132 let124) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let134 () Int (* let125 let125))
(define-fun let135 () Bool (= (mod (- let134 let125) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let136 () Int (* let127 let127))
(define-fun let137 () Bool (= (mod (- let136 let127) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let138 () Int (* let129 let129))
(define-fun let139 () Bool (= (mod (- let138 let129) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let140 () Int (* let12 let12))
(define-fun let141 () Bool (= (mod (- let140 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let142 () Int (* let10 let10))
(define-fun let143 () Bool (= (mod (- let142 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let144 () Int (* let8 let8))
(define-fun let145 () Bool (= (mod (- let144 let8) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let146 () Bool (and let145 let143 let141 let139 let137 let135 let133))
(define-fun let147 () Bool (and let146 let93 let35))
(define-fun let148 () Bool (=> let147 let14))
(define-fun let149 () Bool (not let148))
(define-fun let8!p () (Poly Int) (PConst fresh_pf0_shift_bit0))
(define-fun let144!p () (Poly Int) (PMul let8!p let8!p))
(define-fun let10!p () (Poly Int) (PConst fresh_pf1_shift_bit1))
(define-fun let142!p () (Poly Int) (PMul let10!p let10!p))
(define-fun let12!p () (Poly Int) (PConst fresh_pf2_shift_bit2))
(define-fun let140!p () (Poly Int) (PMul let12!p let12!p))
(define-fun let129!p () (Poly Int) (PConst fresh_pf3_shift_bit3))
(define-fun let138!p () (Poly Int) (PMul let129!p let129!p))
(define-fun let127!p () (Poly Int) (PConst fresh_pf4_shift_bit4))
(define-fun let136!p () (Poly Int) (PMul let127!p let127!p))
(define-fun let125!p () (Poly Int) (PConst fresh_pf5_shift_bit5))
(define-fun let134!p () (Poly Int) (PMul let125!p let125!p))
(define-fun let3!p () (Poly Int) (PConst 2))
(define-fun let11!p () (Poly Int) (PMul let10!p let3!p))
(define-fun let0!p () (Poly Int) (PConst 4))
(define-fun let131!p () (Poly Int) (PMul let12!p let0!p))
(define-fun let75!p () (Poly Int) (PConst 8))
(define-fun let130!p () (Poly Int) (PMul let129!p let75!p))
(define-fun let72!p () (Poly Int) (PConst 16))
(define-fun let128!p () (Poly Int) (PMul let127!p let72!p))
(define-fun let69!p () (Poly Int) (PConst 32))
(define-fun let126!p () (Poly Int) (PMul let125!p let69!p))
(define-fun let132!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let8!p let11!p) let131!p) let130!p) let128!p) let126!p))
(define-fun let16!p () (Poly Int) (PConst b_def_1_bit2))
(define-fun let26!p () (Poly Int) (PConst a_def_1_bit2))
(define-fun let64!p () (Poly Int) (PConst 7))
(define-fun let121!p () (Poly Int) (PMul let26!p let64!p))
(define-fun let19!p () (Poly Int) (PConst b_def_1_bit1))
(define-fun let22!p () (Poly Int) (PConst b_def_1_bit0))
(define-fun let29!p () (Poly Int) (PConst a_def_1_bit1))
(define-fun let107!p () (Poly Int) (PMul let29!p let3!p))
(define-fun let32!p () (Poly Int) (PConst a_def_1_bit0))
(define-fun let106!p () (Poly Int) (PMul let32!p let0!p))
(define-fun let108!p () (Poly Int) (PAdd (PAdd let26!p let107!p) let106!p))
(define-fun let110!p () (Poly Int) (PMul let108!p let3!p))
(define-fun let109!p () (Poly Int) (PNeg let108!p))
(define-fun let111!p () (Poly Int) (PAdd let110!p let109!p))
(define-fun let112!p () (Poly Int) (PMul let22!p let111!p))
(define-fun let113!p () (Poly Int) (PAdd let112!p let108!p))
(define-fun let115!p () (Poly Int) (PMul let113!p let0!p))
(define-fun let114!p () (Poly Int) (PNeg let113!p))
(define-fun let116!p () (Poly Int) (PAdd let115!p let114!p))
(define-fun let117!p () (Poly Int) (PMul let19!p let116!p))
(define-fun let118!p () (Poly Int) (PAdd let117!p let113!p))
(define-fun let95!p () (Poly Int) (PMul let26!p let3!p))
(define-fun let94!p () (Poly Int) (PNeg let26!p))
(define-fun let96!p () (Poly Int) (PAdd let95!p let94!p))
(define-fun let97!p () (Poly Int) (PMul let22!p let96!p))
(define-fun let98!p () (Poly Int) (PAdd let97!p let26!p))
(define-fun let100!p () (Poly Int) (PMul let98!p let0!p))
(define-fun let99!p () (Poly Int) (PNeg let98!p))
(define-fun let101!p () (Poly Int) (PAdd let100!p let99!p))
(define-fun let102!p () (Poly Int) (PMul let19!p let101!p))
(define-fun let103!p () (Poly Int) (PAdd let102!p let98!p))
(define-fun let36!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let104!p () (Poly Int) (PAdd let103!p let36!p))
(define-fun let105!p () (Poly Int) (PMul let26!p let104!p))
(define-fun let119!p () (Poly Int) (PAdd let118!p let105!p))
(define-fun let120!p () (Poly Int) (PNeg let119!p))
(define-fun let122!p () (Poly Int) (PAdd let121!p let120!p))
(define-fun let123!p () (Poly Int) (PMul let16!p let122!p))
(define-fun let124!p () (Poly Int) (PAdd let123!p let119!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf6_shift_bit0))
(define-fun let91!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let4!p () (Poly Int) (PConst fresh_pf7_shift_bit1))
(define-fun let89!p () (Poly Int) (PMul let4!p let4!p))
(define-fun let6!p () (Poly Int) (PConst fresh_pf8_shift_bit2))
(define-fun let87!p () (Poly Int) (PMul let6!p let6!p))
(define-fun let76!p () (Poly Int) (PConst fresh_pf9_shift_bit3))
(define-fun let85!p () (Poly Int) (PMul let76!p let76!p))
(define-fun let73!p () (Poly Int) (PConst fresh_pf10_shift_bit4))
(define-fun let83!p () (Poly Int) (PMul let73!p let73!p))
(define-fun let70!p () (Poly Int) (PConst fresh_pf11_shift_bit5))
(define-fun let81!p () (Poly Int) (PMul let70!p let70!p))
(define-fun let5!p () (Poly Int) (PMul let4!p let3!p))
(define-fun let78!p () (Poly Int) (PMul let6!p let0!p))
(define-fun let77!p () (Poly Int) (PMul let76!p let75!p))
(define-fun let74!p () (Poly Int) (PMul let73!p let72!p))
(define-fun let71!p () (Poly Int) (PMul let70!p let69!p))
(define-fun let79!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let1!p let5!p) let78!p) let77!p) let74!p) let71!p))
(define-fun let15!p () (Poly Int) (PConst b_def_2_bit2))
(define-fun let25!p () (Poly Int) (PConst a_def_2_bit2))
(define-fun let65!p () (Poly Int) (PMul let25!p let64!p))
(define-fun let18!p () (Poly Int) (PConst b_def_2_bit1))
(define-fun let21!p () (Poly Int) (PConst b_def_2_bit0))
(define-fun let28!p () (Poly Int) (PConst a_def_2_bit1))
(define-fun let50!p () (Poly Int) (PMul let28!p let3!p))
(define-fun let31!p () (Poly Int) (PConst a_def_2_bit0))
(define-fun let49!p () (Poly Int) (PMul let31!p let0!p))
(define-fun let51!p () (Poly Int) (PAdd (PAdd let25!p let50!p) let49!p))
(define-fun let53!p () (Poly Int) (PMul let51!p let3!p))
(define-fun let52!p () (Poly Int) (PNeg let51!p))
(define-fun let54!p () (Poly Int) (PAdd let53!p let52!p))
(define-fun let55!p () (Poly Int) (PMul let21!p let54!p))
(define-fun let56!p () (Poly Int) (PAdd let55!p let51!p))
(define-fun let58!p () (Poly Int) (PMul let56!p let0!p))
(define-fun let57!p () (Poly Int) (PNeg let56!p))
(define-fun let59!p () (Poly Int) (PAdd let58!p let57!p))
(define-fun let60!p () (Poly Int) (PMul let18!p let59!p))
(define-fun let61!p () (Poly Int) (PAdd let60!p let56!p))
(define-fun let38!p () (Poly Int) (PMul let25!p let3!p))
(define-fun let37!p () (Poly Int) (PNeg let25!p))
(define-fun let39!p () (Poly Int) (PAdd let38!p let37!p))
(define-fun let40!p () (Poly Int) (PMul let21!p let39!p))
(define-fun let41!p () (Poly Int) (PAdd let40!p let25!p))
(define-fun let43!p () (Poly Int) (PMul let41!p let0!p))
(define-fun let42!p () (Poly Int) (PNeg let41!p))
(define-fun let44!p () (Poly Int) (PAdd let43!p let42!p))
(define-fun let45!p () (Poly Int) (PMul let18!p let44!p))
(define-fun let46!p () (Poly Int) (PAdd let45!p let41!p))
(define-fun let47!p () (Poly Int) (PAdd let46!p let36!p))
(define-fun let48!p () (Poly Int) (PMul let25!p let47!p))
(define-fun let62!p () (Poly Int) (PAdd let61!p let48!p))
(define-fun let63!p () (Poly Int) (PNeg let62!p))
(define-fun let66!p () (Poly Int) (PAdd let65!p let63!p))
(define-fun let67!p () (Poly Int) (PMul let15!p let66!p))
(define-fun let68!p () (Poly Int) (PAdd let67!p let62!p))
(define-fun let9!p () (Poly Int) (PMul let8!p let0!p))
(define-fun let13!p () (Poly Int) (PAdd (PAdd let12!p let11!p) let9!p))
(define-fun let2!p () (Poly Int) (PMul let1!p let0!p))
(define-fun let7!p () (Poly Int) (PAdd (PAdd let6!p let5!p) let2!p))
; native part
(assert (>= fresh_pf6_shift_bit0 0)) ; native 0
(assert (< fresh_pf6_shift_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf7_shift_bit1 0)) ; native 2
(assert (< fresh_pf7_shift_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf8_shift_bit2 0)) ; native 4
(assert (< fresh_pf8_shift_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf0_shift_bit0 0)) ; native 6
(assert (< fresh_pf0_shift_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf1_shift_bit1 0)) ; native 8
(assert (< fresh_pf1_shift_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf2_shift_bit2 0)) ; native 10
(assert (< fresh_pf2_shift_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= b_def_2_bit2 0)) ; native 12
(assert (< b_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= b_def_1_bit2 0)) ; native 14
(assert (< b_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= b_def_2_bit1 0)) ; native 16
(assert (< b_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= b_def_1_bit1 0)) ; native 18
(assert (< b_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= b_def_2_bit0 0)) ; native 20
(assert (< b_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= b_def_1_bit0 0)) ; native 22
(assert (< b_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= a_def_2_bit2 0)) ; native 24
(assert (< a_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= a_def_1_bit2 0)) ; native 26
(assert (< a_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= a_def_2_bit1 0)) ; native 28
(assert (< a_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= a_def_1_bit1 0)) ; native 30
(assert (< a_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= a_def_2_bit0 0)) ; native 32
(assert (< a_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= a_def_1_bit0 0)) ; native 34
(assert (< a_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf11_shift_bit5 0)) ; native 36
(assert (< fresh_pf11_shift_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf10_shift_bit4 0)) ; native 38
(assert (< fresh_pf10_shift_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= fresh_pf9_shift_bit3 0)) ; native 40
(assert (< fresh_pf9_shift_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= fresh_pf5_shift_bit5 0)) ; native 42
(assert (< fresh_pf5_shift_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= fresh_pf4_shift_bit4 0)) ; native 44
(assert (< fresh_pf4_shift_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= fresh_pf3_shift_bit3 0)) ; native 46
(assert (< fresh_pf3_shift_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert let145) ; native 48
(assert let143) ; native 49
(assert let141) ; native 50
(assert let139) ; native 51
(assert let137) ; native 52
(assert let135) ; native 53
(assert let133) ; native 54
(assert let92) ; native 55
(assert let90) ; native 56
(assert let88) ; native 57
(assert let86) ; native 58
(assert let84) ; native 59
(assert let82) ; native 60
(assert let80) ; native 61
(assert let33) ; native 62
(assert let30) ; native 63
(assert let27) ; native 64
(assert let23) ; native 65
(assert let20) ; native 66
(assert let17) ; native 67
(assert (not let14)) ; native 68
; algebraic part
(assert (eqmodP1 let144!p let8!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 48
(assert (eqmodP1 let142!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 49
(assert (eqmodP1 let140!p let12!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 50
(assert (eqmodP1 let138!p let129!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 51
(assert (eqmodP1 let136!p let127!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 52
(assert (eqmodP1 let134!p let125!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 53
(assert (eqmodP1 let132!p let124!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 54
(assert (eqmodP1 let91!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 55
(assert (eqmodP1 let89!p let4!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 56
(assert (eqmodP1 let87!p let6!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 57
(assert (eqmodP1 let85!p let76!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 58
(assert (eqmodP1 let83!p let73!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 59
(assert (eqmodP1 let81!p let70!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 60
(assert (eqmodP1 let79!p let68!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 61
(assert (eqmodP1 let32!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 62
(assert (eqmodP1 let29!p let28!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 63
(assert (eqmodP1 let26!p let25!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 64
(assert (eqmodP1 let22!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 65
(assert (eqmodP1 let19!p let18!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 66
(assert (eqmodP1 let16!p let15!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 67
(assert (not (eqmodP1 let13!p let7!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 68
(check-sat)
(exit)
