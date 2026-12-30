; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvor_6.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 12/12/12/12 disj 0/0/0/0 neg 1/1/1/1 other 48/0/48/0; selectors 0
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
(declare-fun b_def_2_bit5 () Int)
(declare-fun a_def_2_bit5 () Int)
(declare-fun b_def_2_bit4 () Int)
(declare-fun a_def_2_bit4 () Int)
(declare-fun b_def_2_bit3 () Int)
(declare-fun a_def_2_bit3 () Int)
(declare-fun b_def_2_bit2 () Int)
(declare-fun a_def_2_bit2 () Int)
(declare-fun b_def_2_bit1 () Int)
(declare-fun a_def_2_bit1 () Int)
(declare-fun b_def_2_bit0 () Int)
(declare-fun a_def_2_bit0 () Int)
(declare-fun b_def_1_bit5 () Int)
(declare-fun a_def_1_bit5 () Int)
(declare-fun b_def_1_bit4 () Int)
(declare-fun a_def_1_bit4 () Int)
(declare-fun b_def_1_bit3 () Int)
(declare-fun a_def_1_bit3 () Int)
(declare-fun b_def_1_bit2 () Int)
(declare-fun a_def_1_bit2 () Int)
(declare-fun b_def_1_bit1 () Int)
(declare-fun a_def_1_bit1 () Int)
(declare-fun b_def_1_bit0 () Int)
(declare-fun a_def_1_bit0 () Int)
(define-fun let0 () Int 32)
(define-fun let1 () Int 1)
(define-fun let2 () Int b_def_2_bit5)
(define-fun let3 () Int (- let2))
(define-fun let4 () Int (+ let3 let1))
(define-fun let5 () Int a_def_2_bit5)
(define-fun let6 () Int (- let5))
(define-fun let7 () Int (+ let6 let1))
(define-fun let8 () Int (* let7 let4))
(define-fun let9 () Int (- let8))
(define-fun let10 () Int (+ let9 let1))
(define-fun let11 () Int (* let10 let0))
(define-fun let12 () Int 16)
(define-fun let13 () Int b_def_2_bit4)
(define-fun let14 () Int (- let13))
(define-fun let15 () Int (+ let14 let1))
(define-fun let16 () Int a_def_2_bit4)
(define-fun let17 () Int (- let16))
(define-fun let18 () Int (+ let17 let1))
(define-fun let19 () Int (* let18 let15))
(define-fun let20 () Int (- let19))
(define-fun let21 () Int (+ let20 let1))
(define-fun let22 () Int (* let21 let12))
(define-fun let23 () Int 8)
(define-fun let24 () Int b_def_2_bit3)
(define-fun let25 () Int (- let24))
(define-fun let26 () Int (+ let25 let1))
(define-fun let27 () Int a_def_2_bit3)
(define-fun let28 () Int (- let27))
(define-fun let29 () Int (+ let28 let1))
(define-fun let30 () Int (* let29 let26))
(define-fun let31 () Int (- let30))
(define-fun let32 () Int (+ let31 let1))
(define-fun let33 () Int (* let32 let23))
(define-fun let34 () Int 4)
(define-fun let35 () Int b_def_2_bit2)
(define-fun let36 () Int (- let35))
(define-fun let37 () Int (+ let36 let1))
(define-fun let38 () Int a_def_2_bit2)
(define-fun let39 () Int (- let38))
(define-fun let40 () Int (+ let39 let1))
(define-fun let41 () Int (* let40 let37))
(define-fun let42 () Int (- let41))
(define-fun let43 () Int (+ let42 let1))
(define-fun let44 () Int (* let43 let34))
(define-fun let45 () Int 2)
(define-fun let46 () Int b_def_2_bit1)
(define-fun let47 () Int (- let46))
(define-fun let48 () Int (+ let47 let1))
(define-fun let49 () Int a_def_2_bit1)
(define-fun let50 () Int (- let49))
(define-fun let51 () Int (+ let50 let1))
(define-fun let52 () Int (* let51 let48))
(define-fun let53 () Int (- let52))
(define-fun let54 () Int (+ let53 let1))
(define-fun let55 () Int (* let54 let45))
(define-fun let56 () Int b_def_2_bit0)
(define-fun let57 () Int (- let56))
(define-fun let58 () Int (+ let57 let1))
(define-fun let59 () Int a_def_2_bit0)
(define-fun let60 () Int (- let59))
(define-fun let61 () Int (+ let60 let1))
(define-fun let62 () Int (* let61 let58))
(define-fun let63 () Int (- let62))
(define-fun let64 () Int (+ let63 let1))
(define-fun let65 () Int (+ let64 let55 let44 let33 let22 let11))
(define-fun let66 () Int b_def_1_bit5)
(define-fun let67 () Int (- let66))
(define-fun let68 () Int (+ let67 let1))
(define-fun let69 () Int a_def_1_bit5)
(define-fun let70 () Int (- let69))
(define-fun let71 () Int (+ let70 let1))
(define-fun let72 () Int (* let71 let68))
(define-fun let73 () Int (- let72))
(define-fun let74 () Int (+ let73 let1))
(define-fun let75 () Int (* let74 let0))
(define-fun let76 () Int b_def_1_bit4)
(define-fun let77 () Int (- let76))
(define-fun let78 () Int (+ let77 let1))
(define-fun let79 () Int a_def_1_bit4)
(define-fun let80 () Int (- let79))
(define-fun let81 () Int (+ let80 let1))
(define-fun let82 () Int (* let81 let78))
(define-fun let83 () Int (- let82))
(define-fun let84 () Int (+ let83 let1))
(define-fun let85 () Int (* let84 let12))
(define-fun let86 () Int b_def_1_bit3)
(define-fun let87 () Int (- let86))
(define-fun let88 () Int (+ let87 let1))
(define-fun let89 () Int a_def_1_bit3)
(define-fun let90 () Int (- let89))
(define-fun let91 () Int (+ let90 let1))
(define-fun let92 () Int (* let91 let88))
(define-fun let93 () Int (- let92))
(define-fun let94 () Int (+ let93 let1))
(define-fun let95 () Int (* let94 let23))
(define-fun let96 () Int b_def_1_bit2)
(define-fun let97 () Int (- let96))
(define-fun let98 () Int (+ let97 let1))
(define-fun let99 () Int a_def_1_bit2)
(define-fun let100 () Int (- let99))
(define-fun let101 () Int (+ let100 let1))
(define-fun let102 () Int (* let101 let98))
(define-fun let103 () Int (- let102))
(define-fun let104 () Int (+ let103 let1))
(define-fun let105 () Int (* let104 let34))
(define-fun let106 () Int b_def_1_bit1)
(define-fun let107 () Int (- let106))
(define-fun let108 () Int (+ let107 let1))
(define-fun let109 () Int a_def_1_bit1)
(define-fun let110 () Int (- let109))
(define-fun let111 () Int (+ let110 let1))
(define-fun let112 () Int (* let111 let108))
(define-fun let113 () Int (- let112))
(define-fun let114 () Int (+ let113 let1))
(define-fun let115 () Int (* let114 let45))
(define-fun let116 () Int b_def_1_bit0)
(define-fun let117 () Int (- let116))
(define-fun let118 () Int (+ let117 let1))
(define-fun let119 () Int a_def_1_bit0)
(define-fun let120 () Int (- let119))
(define-fun let121 () Int (+ let120 let1))
(define-fun let122 () Int (* let121 let118))
(define-fun let123 () Int (- let122))
(define-fun let124 () Int (+ let123 let1))
(define-fun let125 () Int (+ let124 let115 let105 let95 let85 let75))
(define-fun let126 () Bool (= (mod (- let125 let65) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let127 () Bool (= (mod (- let66 let2) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let128 () Bool (= (mod (- let76 let13) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let129 () Bool (= (mod (- let86 let24) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let130 () Bool (= (mod (- let96 let35) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let131 () Bool (= (mod (- let106 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let132 () Bool (= (mod (- let116 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let133 () Bool (and let132 let131 let130 let129 let128 let127))
(define-fun let134 () Bool (= (mod (- let69 let5) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let135 () Bool (= (mod (- let79 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let136 () Bool (= (mod (- let89 let27) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let137 () Bool (= (mod (- let99 let38) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let138 () Bool (= (mod (- let109 let49) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let139 () Bool (= (mod (- let119 let59) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let140 () Bool (and let139 let138 let137 let136 let135 let134))
(define-fun let141 () Bool (and let140 let133))
(define-fun let142 () Bool (=> let141 let126))
(define-fun let143 () Bool (not let142))
(define-fun let119!p () (Poly Int) (PConst a_def_1_bit0))
(define-fun let59!p () (Poly Int) (PConst a_def_2_bit0))
(define-fun let109!p () (Poly Int) (PConst a_def_1_bit1))
(define-fun let49!p () (Poly Int) (PConst a_def_2_bit1))
(define-fun let99!p () (Poly Int) (PConst a_def_1_bit2))
(define-fun let38!p () (Poly Int) (PConst a_def_2_bit2))
(define-fun let89!p () (Poly Int) (PConst a_def_1_bit3))
(define-fun let27!p () (Poly Int) (PConst a_def_2_bit3))
(define-fun let79!p () (Poly Int) (PConst a_def_1_bit4))
(define-fun let16!p () (Poly Int) (PConst a_def_2_bit4))
(define-fun let69!p () (Poly Int) (PConst a_def_1_bit5))
(define-fun let5!p () (Poly Int) (PConst a_def_2_bit5))
(define-fun let116!p () (Poly Int) (PConst b_def_1_bit0))
(define-fun let56!p () (Poly Int) (PConst b_def_2_bit0))
(define-fun let106!p () (Poly Int) (PConst b_def_1_bit1))
(define-fun let46!p () (Poly Int) (PConst b_def_2_bit1))
(define-fun let96!p () (Poly Int) (PConst b_def_1_bit2))
(define-fun let35!p () (Poly Int) (PConst b_def_2_bit2))
(define-fun let86!p () (Poly Int) (PConst b_def_1_bit3))
(define-fun let24!p () (Poly Int) (PConst b_def_2_bit3))
(define-fun let76!p () (Poly Int) (PConst b_def_1_bit4))
(define-fun let13!p () (Poly Int) (PConst b_def_2_bit4))
(define-fun let66!p () (Poly Int) (PConst b_def_1_bit5))
(define-fun let2!p () (Poly Int) (PConst b_def_2_bit5))
(define-fun let120!p () (Poly Int) (PNeg let119!p))
(define-fun let1!p () (Poly Int) (PConst 1))
(define-fun let121!p () (Poly Int) (PAdd let120!p let1!p))
(define-fun let117!p () (Poly Int) (PNeg let116!p))
(define-fun let118!p () (Poly Int) (PAdd let117!p let1!p))
(define-fun let122!p () (Poly Int) (PMul let121!p let118!p))
(define-fun let123!p () (Poly Int) (PNeg let122!p))
(define-fun let124!p () (Poly Int) (PAdd let123!p let1!p))
(define-fun let110!p () (Poly Int) (PNeg let109!p))
(define-fun let111!p () (Poly Int) (PAdd let110!p let1!p))
(define-fun let107!p () (Poly Int) (PNeg let106!p))
(define-fun let108!p () (Poly Int) (PAdd let107!p let1!p))
(define-fun let112!p () (Poly Int) (PMul let111!p let108!p))
(define-fun let113!p () (Poly Int) (PNeg let112!p))
(define-fun let114!p () (Poly Int) (PAdd let113!p let1!p))
(define-fun let45!p () (Poly Int) (PConst 2))
(define-fun let115!p () (Poly Int) (PMul let114!p let45!p))
(define-fun let100!p () (Poly Int) (PNeg let99!p))
(define-fun let101!p () (Poly Int) (PAdd let100!p let1!p))
(define-fun let97!p () (Poly Int) (PNeg let96!p))
(define-fun let98!p () (Poly Int) (PAdd let97!p let1!p))
(define-fun let102!p () (Poly Int) (PMul let101!p let98!p))
(define-fun let103!p () (Poly Int) (PNeg let102!p))
(define-fun let104!p () (Poly Int) (PAdd let103!p let1!p))
(define-fun let34!p () (Poly Int) (PConst 4))
(define-fun let105!p () (Poly Int) (PMul let104!p let34!p))
(define-fun let90!p () (Poly Int) (PNeg let89!p))
(define-fun let91!p () (Poly Int) (PAdd let90!p let1!p))
(define-fun let87!p () (Poly Int) (PNeg let86!p))
(define-fun let88!p () (Poly Int) (PAdd let87!p let1!p))
(define-fun let92!p () (Poly Int) (PMul let91!p let88!p))
(define-fun let93!p () (Poly Int) (PNeg let92!p))
(define-fun let94!p () (Poly Int) (PAdd let93!p let1!p))
(define-fun let23!p () (Poly Int) (PConst 8))
(define-fun let95!p () (Poly Int) (PMul let94!p let23!p))
(define-fun let80!p () (Poly Int) (PNeg let79!p))
(define-fun let81!p () (Poly Int) (PAdd let80!p let1!p))
(define-fun let77!p () (Poly Int) (PNeg let76!p))
(define-fun let78!p () (Poly Int) (PAdd let77!p let1!p))
(define-fun let82!p () (Poly Int) (PMul let81!p let78!p))
(define-fun let83!p () (Poly Int) (PNeg let82!p))
(define-fun let84!p () (Poly Int) (PAdd let83!p let1!p))
(define-fun let12!p () (Poly Int) (PConst 16))
(define-fun let85!p () (Poly Int) (PMul let84!p let12!p))
(define-fun let70!p () (Poly Int) (PNeg let69!p))
(define-fun let71!p () (Poly Int) (PAdd let70!p let1!p))
(define-fun let67!p () (Poly Int) (PNeg let66!p))
(define-fun let68!p () (Poly Int) (PAdd let67!p let1!p))
(define-fun let72!p () (Poly Int) (PMul let71!p let68!p))
(define-fun let73!p () (Poly Int) (PNeg let72!p))
(define-fun let74!p () (Poly Int) (PAdd let73!p let1!p))
(define-fun let0!p () (Poly Int) (PConst 32))
(define-fun let75!p () (Poly Int) (PMul let74!p let0!p))
(define-fun let125!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let124!p let115!p) let105!p) let95!p) let85!p) let75!p))
(define-fun let60!p () (Poly Int) (PNeg let59!p))
(define-fun let61!p () (Poly Int) (PAdd let60!p let1!p))
(define-fun let57!p () (Poly Int) (PNeg let56!p))
(define-fun let58!p () (Poly Int) (PAdd let57!p let1!p))
(define-fun let62!p () (Poly Int) (PMul let61!p let58!p))
(define-fun let63!p () (Poly Int) (PNeg let62!p))
(define-fun let64!p () (Poly Int) (PAdd let63!p let1!p))
(define-fun let50!p () (Poly Int) (PNeg let49!p))
(define-fun let51!p () (Poly Int) (PAdd let50!p let1!p))
(define-fun let47!p () (Poly Int) (PNeg let46!p))
(define-fun let48!p () (Poly Int) (PAdd let47!p let1!p))
(define-fun let52!p () (Poly Int) (PMul let51!p let48!p))
(define-fun let53!p () (Poly Int) (PNeg let52!p))
(define-fun let54!p () (Poly Int) (PAdd let53!p let1!p))
(define-fun let55!p () (Poly Int) (PMul let54!p let45!p))
(define-fun let39!p () (Poly Int) (PNeg let38!p))
(define-fun let40!p () (Poly Int) (PAdd let39!p let1!p))
(define-fun let36!p () (Poly Int) (PNeg let35!p))
(define-fun let37!p () (Poly Int) (PAdd let36!p let1!p))
(define-fun let41!p () (Poly Int) (PMul let40!p let37!p))
(define-fun let42!p () (Poly Int) (PNeg let41!p))
(define-fun let43!p () (Poly Int) (PAdd let42!p let1!p))
(define-fun let44!p () (Poly Int) (PMul let43!p let34!p))
(define-fun let28!p () (Poly Int) (PNeg let27!p))
(define-fun let29!p () (Poly Int) (PAdd let28!p let1!p))
(define-fun let25!p () (Poly Int) (PNeg let24!p))
(define-fun let26!p () (Poly Int) (PAdd let25!p let1!p))
(define-fun let30!p () (Poly Int) (PMul let29!p let26!p))
(define-fun let31!p () (Poly Int) (PNeg let30!p))
(define-fun let32!p () (Poly Int) (PAdd let31!p let1!p))
(define-fun let33!p () (Poly Int) (PMul let32!p let23!p))
(define-fun let17!p () (Poly Int) (PNeg let16!p))
(define-fun let18!p () (Poly Int) (PAdd let17!p let1!p))
(define-fun let14!p () (Poly Int) (PNeg let13!p))
(define-fun let15!p () (Poly Int) (PAdd let14!p let1!p))
(define-fun let19!p () (Poly Int) (PMul let18!p let15!p))
(define-fun let20!p () (Poly Int) (PNeg let19!p))
(define-fun let21!p () (Poly Int) (PAdd let20!p let1!p))
(define-fun let22!p () (Poly Int) (PMul let21!p let12!p))
(define-fun let6!p () (Poly Int) (PNeg let5!p))
(define-fun let7!p () (Poly Int) (PAdd let6!p let1!p))
(define-fun let3!p () (Poly Int) (PNeg let2!p))
(define-fun let4!p () (Poly Int) (PAdd let3!p let1!p))
(define-fun let8!p () (Poly Int) (PMul let7!p let4!p))
(define-fun let9!p () (Poly Int) (PNeg let8!p))
(define-fun let10!p () (Poly Int) (PAdd let9!p let1!p))
(define-fun let11!p () (Poly Int) (PMul let10!p let0!p))
(define-fun let65!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let64!p let55!p) let44!p) let33!p) let22!p) let11!p))
; native part
(assert (>= b_def_2_bit5 0)) ; native 0
(assert (< b_def_2_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= a_def_2_bit5 0)) ; native 2
(assert (< a_def_2_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= b_def_2_bit4 0)) ; native 4
(assert (< b_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= a_def_2_bit4 0)) ; native 6
(assert (< a_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= b_def_2_bit3 0)) ; native 8
(assert (< b_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= a_def_2_bit3 0)) ; native 10
(assert (< a_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= b_def_2_bit2 0)) ; native 12
(assert (< b_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= a_def_2_bit2 0)) ; native 14
(assert (< a_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= b_def_2_bit1 0)) ; native 16
(assert (< b_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= a_def_2_bit1 0)) ; native 18
(assert (< a_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= b_def_2_bit0 0)) ; native 20
(assert (< b_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= a_def_2_bit0 0)) ; native 22
(assert (< a_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= b_def_1_bit5 0)) ; native 24
(assert (< b_def_1_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= a_def_1_bit5 0)) ; native 26
(assert (< a_def_1_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= b_def_1_bit4 0)) ; native 28
(assert (< b_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= a_def_1_bit4 0)) ; native 30
(assert (< a_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= b_def_1_bit3 0)) ; native 32
(assert (< b_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= a_def_1_bit3 0)) ; native 34
(assert (< a_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= b_def_1_bit2 0)) ; native 36
(assert (< b_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= a_def_1_bit2 0)) ; native 38
(assert (< a_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= b_def_1_bit1 0)) ; native 40
(assert (< b_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= a_def_1_bit1 0)) ; native 42
(assert (< a_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= b_def_1_bit0 0)) ; native 44
(assert (< b_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= a_def_1_bit0 0)) ; native 46
(assert (< a_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert let139) ; native 48
(assert let138) ; native 49
(assert let137) ; native 50
(assert let136) ; native 51
(assert let135) ; native 52
(assert let134) ; native 53
(assert let132) ; native 54
(assert let131) ; native 55
(assert let130) ; native 56
(assert let129) ; native 57
(assert let128) ; native 58
(assert let127) ; native 59
(assert (not let126)) ; native 60
; algebraic part
(assert (eqmodP1 let119!p let59!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 48
(assert (eqmodP1 let109!p let49!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 49
(assert (eqmodP1 let99!p let38!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 50
(assert (eqmodP1 let89!p let27!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 51
(assert (eqmodP1 let79!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 52
(assert (eqmodP1 let69!p let5!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 53
(assert (eqmodP1 let116!p let56!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 54
(assert (eqmodP1 let106!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 55
(assert (eqmodP1 let96!p let35!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 56
(assert (eqmodP1 let86!p let24!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 57
(assert (eqmodP1 let76!p let13!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 58
(assert (eqmodP1 let66!p let2!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 59
(assert (not (eqmodP1 let125!p let65!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 60
(check-sat)
(exit)
