; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvsgt_6.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 28/28/28/28 disj 0/0/0/0 neg 1/1/1/1 other 76/0/76/0; selectors 0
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
(declare-fun fresh_pf13_cmp_bit6 () Int)
(declare-fun fresh_pf6_cmp_bit6 () Int)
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
(declare-fun fresh_pf12_cmp_bit5 () Int)
(declare-fun fresh_pf11_cmp_bit4 () Int)
(declare-fun fresh_pf10_cmp_bit3 () Int)
(declare-fun fresh_pf9_cmp_bit2 () Int)
(declare-fun fresh_pf8_cmp_bit1 () Int)
(declare-fun fresh_pf7_cmp_bit0 () Int)
(declare-fun fresh_pf5_cmp_bit5 () Int)
(declare-fun fresh_pf4_cmp_bit4 () Int)
(declare-fun fresh_pf3_cmp_bit3 () Int)
(declare-fun fresh_pf2_cmp_bit2 () Int)
(declare-fun fresh_pf1_cmp_bit1 () Int)
(declare-fun fresh_pf0_cmp_bit0 () Int)
(define-fun let0 () Int fresh_pf13_cmp_bit6)
(define-fun let1 () Int fresh_pf6_cmp_bit6)
(define-fun let2 () Bool (= (mod (- let1 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let3 () Int b_def_2_bit5)
(define-fun let4 () Int b_def_1_bit5)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Int b_def_2_bit4)
(define-fun let7 () Int b_def_1_bit4)
(define-fun let8 () Bool (= (mod (- let7 let6) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Int b_def_2_bit3)
(define-fun let10 () Int b_def_1_bit3)
(define-fun let11 () Bool (= (mod (- let10 let9) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let12 () Int b_def_2_bit2)
(define-fun let13 () Int b_def_1_bit2)
(define-fun let14 () Bool (= (mod (- let13 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let15 () Int b_def_2_bit1)
(define-fun let16 () Int b_def_1_bit1)
(define-fun let17 () Bool (= (mod (- let16 let15) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let18 () Int b_def_2_bit0)
(define-fun let19 () Int b_def_1_bit0)
(define-fun let20 () Bool (= (mod (- let19 let18) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Bool (and let20 let17 let14 let11 let8 let5))
(define-fun let22 () Int a_def_2_bit5)
(define-fun let23 () Int a_def_1_bit5)
(define-fun let24 () Bool (= (mod (- let23 let22) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let25 () Int a_def_2_bit4)
(define-fun let26 () Int a_def_1_bit4)
(define-fun let27 () Bool (= (mod (- let26 let25) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let28 () Int a_def_2_bit3)
(define-fun let29 () Int a_def_1_bit3)
(define-fun let30 () Bool (= (mod (- let29 let28) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Int a_def_2_bit2)
(define-fun let32 () Int a_def_1_bit2)
(define-fun let33 () Bool (= (mod (- let32 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let34 () Int a_def_2_bit1)
(define-fun let35 () Int a_def_1_bit1)
(define-fun let36 () Bool (= (mod (- let35 let34) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let37 () Int a_def_2_bit0)
(define-fun let38 () Int a_def_1_bit0)
(define-fun let39 () Bool (= (mod (- let38 let37) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let40 () Bool (and let39 let36 let33 let30 let27 let24))
(define-fun let41 () Bool (and let40 let21))
(define-fun let42 () Int 63)
(define-fun let43 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184481)
(define-fun let44 () Int (* let3 let43))
(define-fun let45 () Int 16)
(define-fun let46 () Int (* let6 let45))
(define-fun let47 () Int 8)
(define-fun let48 () Int (* let9 let47))
(define-fun let49 () Int 4)
(define-fun let50 () Int (* let12 let49))
(define-fun let51 () Int 2)
(define-fun let52 () Int (* let15 let51))
(define-fun let53 () Int (+ let18 let52 let50 let48 let46 let44))
(define-fun let54 () Int (- let53))
(define-fun let55 () Int (* let22 let43))
(define-fun let56 () Int (* let25 let45))
(define-fun let57 () Int (* let28 let47))
(define-fun let58 () Int (* let31 let49))
(define-fun let59 () Int (* let34 let51))
(define-fun let60 () Int (+ let37 let59 let58 let57 let56 let55))
(define-fun let61 () Int (+ let60 let54 let42))
(define-fun let62 () Int 64)
(define-fun let63 () Int (* let0 let62))
(define-fun let64 () Int 32)
(define-fun let65 () Int fresh_pf12_cmp_bit5)
(define-fun let66 () Int (* let65 let64))
(define-fun let67 () Int fresh_pf11_cmp_bit4)
(define-fun let68 () Int (* let67 let45))
(define-fun let69 () Int fresh_pf10_cmp_bit3)
(define-fun let70 () Int (* let69 let47))
(define-fun let71 () Int fresh_pf9_cmp_bit2)
(define-fun let72 () Int (* let71 let49))
(define-fun let73 () Int fresh_pf8_cmp_bit1)
(define-fun let74 () Int (* let73 let51))
(define-fun let75 () Int fresh_pf7_cmp_bit0)
(define-fun let76 () Int (+ let75 let74 let72 let70 let68 let66 let63))
(define-fun let77 () Bool (= (mod (- let76 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let78 () Int (* let0 let0))
(define-fun let79 () Bool (= (mod (- let78 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let80 () Int (* let65 let65))
(define-fun let81 () Bool (= (mod (- let80 let65) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let82 () Int (* let67 let67))
(define-fun let83 () Bool (= (mod (- let82 let67) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let84 () Int (* let69 let69))
(define-fun let85 () Bool (= (mod (- let84 let69) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let86 () Int (* let71 let71))
(define-fun let87 () Bool (= (mod (- let86 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let88 () Int (* let73 let73))
(define-fun let89 () Bool (= (mod (- let88 let73) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let90 () Int (* let75 let75))
(define-fun let91 () Bool (= (mod (- let90 let75) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let92 () Bool (and let91 let89 let87 let85 let83 let81 let79 let77))
(define-fun let93 () Int (* let4 let43))
(define-fun let94 () Int (* let7 let45))
(define-fun let95 () Int (* let10 let47))
(define-fun let96 () Int (* let13 let49))
(define-fun let97 () Int (* let16 let51))
(define-fun let98 () Int (+ let19 let97 let96 let95 let94 let93))
(define-fun let99 () Int (- let98))
(define-fun let100 () Int (* let23 let43))
(define-fun let101 () Int (* let26 let45))
(define-fun let102 () Int (* let29 let47))
(define-fun let103 () Int (* let32 let49))
(define-fun let104 () Int (* let35 let51))
(define-fun let105 () Int (+ let38 let104 let103 let102 let101 let100))
(define-fun let106 () Int (+ let105 let99 let42))
(define-fun let107 () Int (* let1 let62))
(define-fun let108 () Int fresh_pf5_cmp_bit5)
(define-fun let109 () Int (* let108 let64))
(define-fun let110 () Int fresh_pf4_cmp_bit4)
(define-fun let111 () Int (* let110 let45))
(define-fun let112 () Int fresh_pf3_cmp_bit3)
(define-fun let113 () Int (* let112 let47))
(define-fun let114 () Int fresh_pf2_cmp_bit2)
(define-fun let115 () Int (* let114 let49))
(define-fun let116 () Int fresh_pf1_cmp_bit1)
(define-fun let117 () Int (* let116 let51))
(define-fun let118 () Int fresh_pf0_cmp_bit0)
(define-fun let119 () Int (+ let118 let117 let115 let113 let111 let109 let107))
(define-fun let120 () Bool (= (mod (- let119 let106) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let121 () Int (* let1 let1))
(define-fun let122 () Bool (= (mod (- let121 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let123 () Int (* let108 let108))
(define-fun let124 () Bool (= (mod (- let123 let108) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let125 () Int (* let110 let110))
(define-fun let126 () Bool (= (mod (- let125 let110) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let127 () Int (* let112 let112))
(define-fun let128 () Bool (= (mod (- let127 let112) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let129 () Int (* let114 let114))
(define-fun let130 () Bool (= (mod (- let129 let114) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let131 () Int (* let116 let116))
(define-fun let132 () Bool (= (mod (- let131 let116) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let133 () Int (* let118 let118))
(define-fun let134 () Bool (= (mod (- let133 let118) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let135 () Bool (and let134 let132 let130 let128 let126 let124 let122 let120))
(define-fun let136 () Bool (and let135 let92 let41))
(define-fun let137 () Bool (=> let136 let2))
(define-fun let138 () Bool (not let137))
(define-fun let118!p () (Poly Int) (PConst fresh_pf0_cmp_bit0))
(define-fun let133!p () (Poly Int) (PMul let118!p let118!p))
(define-fun let116!p () (Poly Int) (PConst fresh_pf1_cmp_bit1))
(define-fun let131!p () (Poly Int) (PMul let116!p let116!p))
(define-fun let114!p () (Poly Int) (PConst fresh_pf2_cmp_bit2))
(define-fun let129!p () (Poly Int) (PMul let114!p let114!p))
(define-fun let112!p () (Poly Int) (PConst fresh_pf3_cmp_bit3))
(define-fun let127!p () (Poly Int) (PMul let112!p let112!p))
(define-fun let110!p () (Poly Int) (PConst fresh_pf4_cmp_bit4))
(define-fun let125!p () (Poly Int) (PMul let110!p let110!p))
(define-fun let108!p () (Poly Int) (PConst fresh_pf5_cmp_bit5))
(define-fun let123!p () (Poly Int) (PMul let108!p let108!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf6_cmp_bit6))
(define-fun let121!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let51!p () (Poly Int) (PConst 2))
(define-fun let117!p () (Poly Int) (PMul let116!p let51!p))
(define-fun let49!p () (Poly Int) (PConst 4))
(define-fun let115!p () (Poly Int) (PMul let114!p let49!p))
(define-fun let47!p () (Poly Int) (PConst 8))
(define-fun let113!p () (Poly Int) (PMul let112!p let47!p))
(define-fun let45!p () (Poly Int) (PConst 16))
(define-fun let111!p () (Poly Int) (PMul let110!p let45!p))
(define-fun let64!p () (Poly Int) (PConst 32))
(define-fun let109!p () (Poly Int) (PMul let108!p let64!p))
(define-fun let62!p () (Poly Int) (PConst 64))
(define-fun let107!p () (Poly Int) (PMul let1!p let62!p))
(define-fun let119!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let118!p let117!p) let115!p) let113!p) let111!p) let109!p) let107!p))
(define-fun let38!p () (Poly Int) (PConst a_def_1_bit0))
(define-fun let35!p () (Poly Int) (PConst a_def_1_bit1))
(define-fun let104!p () (Poly Int) (PMul let35!p let51!p))
(define-fun let32!p () (Poly Int) (PConst a_def_1_bit2))
(define-fun let103!p () (Poly Int) (PMul let32!p let49!p))
(define-fun let29!p () (Poly Int) (PConst a_def_1_bit3))
(define-fun let102!p () (Poly Int) (PMul let29!p let47!p))
(define-fun let26!p () (Poly Int) (PConst a_def_1_bit4))
(define-fun let101!p () (Poly Int) (PMul let26!p let45!p))
(define-fun let23!p () (Poly Int) (PConst a_def_1_bit5))
(define-fun let43!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184481))
(define-fun let100!p () (Poly Int) (PMul let23!p let43!p))
(define-fun let105!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let38!p let104!p) let103!p) let102!p) let101!p) let100!p))
(define-fun let19!p () (Poly Int) (PConst b_def_1_bit0))
(define-fun let16!p () (Poly Int) (PConst b_def_1_bit1))
(define-fun let97!p () (Poly Int) (PMul let16!p let51!p))
(define-fun let13!p () (Poly Int) (PConst b_def_1_bit2))
(define-fun let96!p () (Poly Int) (PMul let13!p let49!p))
(define-fun let10!p () (Poly Int) (PConst b_def_1_bit3))
(define-fun let95!p () (Poly Int) (PMul let10!p let47!p))
(define-fun let7!p () (Poly Int) (PConst b_def_1_bit4))
(define-fun let94!p () (Poly Int) (PMul let7!p let45!p))
(define-fun let4!p () (Poly Int) (PConst b_def_1_bit5))
(define-fun let93!p () (Poly Int) (PMul let4!p let43!p))
(define-fun let98!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let19!p let97!p) let96!p) let95!p) let94!p) let93!p))
(define-fun let99!p () (Poly Int) (PNeg let98!p))
(define-fun let42!p () (Poly Int) (PConst 63))
(define-fun let106!p () (Poly Int) (PAdd (PAdd let105!p let99!p) let42!p))
(define-fun let75!p () (Poly Int) (PConst fresh_pf7_cmp_bit0))
(define-fun let90!p () (Poly Int) (PMul let75!p let75!p))
(define-fun let73!p () (Poly Int) (PConst fresh_pf8_cmp_bit1))
(define-fun let88!p () (Poly Int) (PMul let73!p let73!p))
(define-fun let71!p () (Poly Int) (PConst fresh_pf9_cmp_bit2))
(define-fun let86!p () (Poly Int) (PMul let71!p let71!p))
(define-fun let69!p () (Poly Int) (PConst fresh_pf10_cmp_bit3))
(define-fun let84!p () (Poly Int) (PMul let69!p let69!p))
(define-fun let67!p () (Poly Int) (PConst fresh_pf11_cmp_bit4))
(define-fun let82!p () (Poly Int) (PMul let67!p let67!p))
(define-fun let65!p () (Poly Int) (PConst fresh_pf12_cmp_bit5))
(define-fun let80!p () (Poly Int) (PMul let65!p let65!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf13_cmp_bit6))
(define-fun let78!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let74!p () (Poly Int) (PMul let73!p let51!p))
(define-fun let72!p () (Poly Int) (PMul let71!p let49!p))
(define-fun let70!p () (Poly Int) (PMul let69!p let47!p))
(define-fun let68!p () (Poly Int) (PMul let67!p let45!p))
(define-fun let66!p () (Poly Int) (PMul let65!p let64!p))
(define-fun let63!p () (Poly Int) (PMul let0!p let62!p))
(define-fun let76!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let75!p let74!p) let72!p) let70!p) let68!p) let66!p) let63!p))
(define-fun let37!p () (Poly Int) (PConst a_def_2_bit0))
(define-fun let34!p () (Poly Int) (PConst a_def_2_bit1))
(define-fun let59!p () (Poly Int) (PMul let34!p let51!p))
(define-fun let31!p () (Poly Int) (PConst a_def_2_bit2))
(define-fun let58!p () (Poly Int) (PMul let31!p let49!p))
(define-fun let28!p () (Poly Int) (PConst a_def_2_bit3))
(define-fun let57!p () (Poly Int) (PMul let28!p let47!p))
(define-fun let25!p () (Poly Int) (PConst a_def_2_bit4))
(define-fun let56!p () (Poly Int) (PMul let25!p let45!p))
(define-fun let22!p () (Poly Int) (PConst a_def_2_bit5))
(define-fun let55!p () (Poly Int) (PMul let22!p let43!p))
(define-fun let60!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let37!p let59!p) let58!p) let57!p) let56!p) let55!p))
(define-fun let18!p () (Poly Int) (PConst b_def_2_bit0))
(define-fun let15!p () (Poly Int) (PConst b_def_2_bit1))
(define-fun let52!p () (Poly Int) (PMul let15!p let51!p))
(define-fun let12!p () (Poly Int) (PConst b_def_2_bit2))
(define-fun let50!p () (Poly Int) (PMul let12!p let49!p))
(define-fun let9!p () (Poly Int) (PConst b_def_2_bit3))
(define-fun let48!p () (Poly Int) (PMul let9!p let47!p))
(define-fun let6!p () (Poly Int) (PConst b_def_2_bit4))
(define-fun let46!p () (Poly Int) (PMul let6!p let45!p))
(define-fun let3!p () (Poly Int) (PConst b_def_2_bit5))
(define-fun let44!p () (Poly Int) (PMul let3!p let43!p))
(define-fun let53!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let18!p let52!p) let50!p) let48!p) let46!p) let44!p))
(define-fun let54!p () (Poly Int) (PNeg let53!p))
(define-fun let61!p () (Poly Int) (PAdd (PAdd let60!p let54!p) let42!p))
; native part
(assert (>= fresh_pf13_cmp_bit6 0)) ; native 0
(assert (< fresh_pf13_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf6_cmp_bit6 0)) ; native 2
(assert (< fresh_pf6_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= b_def_2_bit5 0)) ; native 4
(assert (< b_def_2_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= b_def_1_bit5 0)) ; native 6
(assert (< b_def_1_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= b_def_2_bit4 0)) ; native 8
(assert (< b_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= b_def_1_bit4 0)) ; native 10
(assert (< b_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= b_def_2_bit3 0)) ; native 12
(assert (< b_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= b_def_1_bit3 0)) ; native 14
(assert (< b_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= b_def_2_bit2 0)) ; native 16
(assert (< b_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= b_def_1_bit2 0)) ; native 18
(assert (< b_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= b_def_2_bit1 0)) ; native 20
(assert (< b_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= b_def_1_bit1 0)) ; native 22
(assert (< b_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= b_def_2_bit0 0)) ; native 24
(assert (< b_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= b_def_1_bit0 0)) ; native 26
(assert (< b_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= a_def_2_bit5 0)) ; native 28
(assert (< a_def_2_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= a_def_1_bit5 0)) ; native 30
(assert (< a_def_1_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= a_def_2_bit4 0)) ; native 32
(assert (< a_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= a_def_1_bit4 0)) ; native 34
(assert (< a_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= a_def_2_bit3 0)) ; native 36
(assert (< a_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= a_def_1_bit3 0)) ; native 38
(assert (< a_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= a_def_2_bit2 0)) ; native 40
(assert (< a_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= a_def_1_bit2 0)) ; native 42
(assert (< a_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= a_def_2_bit1 0)) ; native 44
(assert (< a_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= a_def_1_bit1 0)) ; native 46
(assert (< a_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= a_def_2_bit0 0)) ; native 48
(assert (< a_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= a_def_1_bit0 0)) ; native 50
(assert (< a_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= fresh_pf12_cmp_bit5 0)) ; native 52
(assert (< fresh_pf12_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= fresh_pf11_cmp_bit4 0)) ; native 54
(assert (< fresh_pf11_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= fresh_pf10_cmp_bit3 0)) ; native 56
(assert (< fresh_pf10_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= fresh_pf9_cmp_bit2 0)) ; native 58
(assert (< fresh_pf9_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= fresh_pf8_cmp_bit1 0)) ; native 60
(assert (< fresh_pf8_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= fresh_pf7_cmp_bit0 0)) ; native 62
(assert (< fresh_pf7_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= fresh_pf5_cmp_bit5 0)) ; native 64
(assert (< fresh_pf5_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= fresh_pf4_cmp_bit4 0)) ; native 66
(assert (< fresh_pf4_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= fresh_pf3_cmp_bit3 0)) ; native 68
(assert (< fresh_pf3_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= fresh_pf2_cmp_bit2 0)) ; native 70
(assert (< fresh_pf2_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= fresh_pf1_cmp_bit1 0)) ; native 72
(assert (< fresh_pf1_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= fresh_pf0_cmp_bit0 0)) ; native 74
(assert (< fresh_pf0_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert let134) ; native 76
(assert let132) ; native 77
(assert let130) ; native 78
(assert let128) ; native 79
(assert let126) ; native 80
(assert let124) ; native 81
(assert let122) ; native 82
(assert let120) ; native 83
(assert let91) ; native 84
(assert let89) ; native 85
(assert let87) ; native 86
(assert let85) ; native 87
(assert let83) ; native 88
(assert let81) ; native 89
(assert let79) ; native 90
(assert let77) ; native 91
(assert let39) ; native 92
(assert let36) ; native 93
(assert let33) ; native 94
(assert let30) ; native 95
(assert let27) ; native 96
(assert let24) ; native 97
(assert let20) ; native 98
(assert let17) ; native 99
(assert let14) ; native 100
(assert let11) ; native 101
(assert let8) ; native 102
(assert let5) ; native 103
(assert (not let2)) ; native 104
; algebraic part
(assert (eqmodP1 let133!p let118!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 76
(assert (eqmodP1 let131!p let116!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 77
(assert (eqmodP1 let129!p let114!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 78
(assert (eqmodP1 let127!p let112!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 79
(assert (eqmodP1 let125!p let110!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 80
(assert (eqmodP1 let123!p let108!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 81
(assert (eqmodP1 let121!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 82
(assert (eqmodP1 let119!p let106!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 83
(assert (eqmodP1 let90!p let75!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 84
(assert (eqmodP1 let88!p let73!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 85
(assert (eqmodP1 let86!p let71!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 86
(assert (eqmodP1 let84!p let69!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 87
(assert (eqmodP1 let82!p let67!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 88
(assert (eqmodP1 let80!p let65!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 89
(assert (eqmodP1 let78!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 90
(assert (eqmodP1 let76!p let61!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 91
(assert (eqmodP1 let38!p let37!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 92
(assert (eqmodP1 let35!p let34!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 93
(assert (eqmodP1 let32!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 94
(assert (eqmodP1 let29!p let28!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 95
(assert (eqmodP1 let26!p let25!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 96
(assert (eqmodP1 let23!p let22!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 97
(assert (eqmodP1 let19!p let18!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 98
(assert (eqmodP1 let16!p let15!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 99
(assert (eqmodP1 let13!p let12!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 100
(assert (eqmodP1 let10!p let9!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 101
(assert (eqmodP1 let7!p let6!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 102
(assert (eqmodP1 let4!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 103
(assert (not (eqmodP1 let1!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 104
(check-sat)
(exit)
