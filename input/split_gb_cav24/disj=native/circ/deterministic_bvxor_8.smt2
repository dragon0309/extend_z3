; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvxor_8.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 16/16/16/16 disj 0/0/0/0 neg 1/1/1/1 other 64/0/64/0; selectors 0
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
(declare-fun a_def_2_bit7 () Int)
(declare-fun b_def_2_bit7 () Int)
(declare-fun a_def_2_bit6 () Int)
(declare-fun b_def_2_bit6 () Int)
(declare-fun a_def_2_bit5 () Int)
(declare-fun b_def_2_bit5 () Int)
(declare-fun a_def_2_bit4 () Int)
(declare-fun b_def_2_bit4 () Int)
(declare-fun a_def_2_bit3 () Int)
(declare-fun b_def_2_bit3 () Int)
(declare-fun a_def_2_bit2 () Int)
(declare-fun b_def_2_bit2 () Int)
(declare-fun a_def_2_bit1 () Int)
(declare-fun b_def_2_bit1 () Int)
(declare-fun a_def_2_bit0 () Int)
(declare-fun b_def_2_bit0 () Int)
(declare-fun a_def_1_bit7 () Int)
(declare-fun b_def_1_bit7 () Int)
(declare-fun a_def_1_bit6 () Int)
(declare-fun b_def_1_bit6 () Int)
(declare-fun a_def_1_bit5 () Int)
(declare-fun b_def_1_bit5 () Int)
(declare-fun a_def_1_bit4 () Int)
(declare-fun b_def_1_bit4 () Int)
(declare-fun a_def_1_bit3 () Int)
(declare-fun b_def_1_bit3 () Int)
(declare-fun a_def_1_bit2 () Int)
(declare-fun b_def_1_bit2 () Int)
(declare-fun a_def_1_bit1 () Int)
(declare-fun b_def_1_bit1 () Int)
(declare-fun a_def_1_bit0 () Int)
(declare-fun b_def_1_bit0 () Int)
(define-fun let0 () Int 128)
(define-fun let1 () Int 2)
(define-fun let2 () Int a_def_2_bit7)
(define-fun let3 () Int b_def_2_bit7)
(define-fun let4 () Int (* let3 let2 let1))
(define-fun let5 () Int (- let4))
(define-fun let6 () Int (+ let3 let2 let5))
(define-fun let7 () Int (* let6 let0))
(define-fun let8 () Int 64)
(define-fun let9 () Int a_def_2_bit6)
(define-fun let10 () Int b_def_2_bit6)
(define-fun let11 () Int (* let10 let9 let1))
(define-fun let12 () Int (- let11))
(define-fun let13 () Int (+ let10 let9 let12))
(define-fun let14 () Int (* let13 let8))
(define-fun let15 () Int 32)
(define-fun let16 () Int a_def_2_bit5)
(define-fun let17 () Int b_def_2_bit5)
(define-fun let18 () Int (* let17 let16 let1))
(define-fun let19 () Int (- let18))
(define-fun let20 () Int (+ let17 let16 let19))
(define-fun let21 () Int (* let20 let15))
(define-fun let22 () Int 16)
(define-fun let23 () Int a_def_2_bit4)
(define-fun let24 () Int b_def_2_bit4)
(define-fun let25 () Int (* let24 let23 let1))
(define-fun let26 () Int (- let25))
(define-fun let27 () Int (+ let24 let23 let26))
(define-fun let28 () Int (* let27 let22))
(define-fun let29 () Int 8)
(define-fun let30 () Int a_def_2_bit3)
(define-fun let31 () Int b_def_2_bit3)
(define-fun let32 () Int (* let31 let30 let1))
(define-fun let33 () Int (- let32))
(define-fun let34 () Int (+ let31 let30 let33))
(define-fun let35 () Int (* let34 let29))
(define-fun let36 () Int 4)
(define-fun let37 () Int a_def_2_bit2)
(define-fun let38 () Int b_def_2_bit2)
(define-fun let39 () Int (* let38 let37 let1))
(define-fun let40 () Int (- let39))
(define-fun let41 () Int (+ let38 let37 let40))
(define-fun let42 () Int (* let41 let36))
(define-fun let43 () Int a_def_2_bit1)
(define-fun let44 () Int b_def_2_bit1)
(define-fun let45 () Int (* let44 let43 let1))
(define-fun let46 () Int (- let45))
(define-fun let47 () Int (+ let44 let43 let46))
(define-fun let48 () Int (* let47 let1))
(define-fun let49 () Int a_def_2_bit0)
(define-fun let50 () Int b_def_2_bit0)
(define-fun let51 () Int (* let50 let49 let1))
(define-fun let52 () Int (- let51))
(define-fun let53 () Int (+ let50 let49 let52))
(define-fun let54 () Int (+ let53 let48 let42 let35 let28 let21 let14 let7))
(define-fun let55 () Int a_def_1_bit7)
(define-fun let56 () Int b_def_1_bit7)
(define-fun let57 () Int (* let56 let55 let1))
(define-fun let58 () Int (- let57))
(define-fun let59 () Int (+ let56 let55 let58))
(define-fun let60 () Int (* let59 let0))
(define-fun let61 () Int a_def_1_bit6)
(define-fun let62 () Int b_def_1_bit6)
(define-fun let63 () Int (* let62 let61 let1))
(define-fun let64 () Int (- let63))
(define-fun let65 () Int (+ let62 let61 let64))
(define-fun let66 () Int (* let65 let8))
(define-fun let67 () Int a_def_1_bit5)
(define-fun let68 () Int b_def_1_bit5)
(define-fun let69 () Int (* let68 let67 let1))
(define-fun let70 () Int (- let69))
(define-fun let71 () Int (+ let68 let67 let70))
(define-fun let72 () Int (* let71 let15))
(define-fun let73 () Int a_def_1_bit4)
(define-fun let74 () Int b_def_1_bit4)
(define-fun let75 () Int (* let74 let73 let1))
(define-fun let76 () Int (- let75))
(define-fun let77 () Int (+ let74 let73 let76))
(define-fun let78 () Int (* let77 let22))
(define-fun let79 () Int a_def_1_bit3)
(define-fun let80 () Int b_def_1_bit3)
(define-fun let81 () Int (* let80 let79 let1))
(define-fun let82 () Int (- let81))
(define-fun let83 () Int (+ let80 let79 let82))
(define-fun let84 () Int (* let83 let29))
(define-fun let85 () Int a_def_1_bit2)
(define-fun let86 () Int b_def_1_bit2)
(define-fun let87 () Int (* let86 let85 let1))
(define-fun let88 () Int (- let87))
(define-fun let89 () Int (+ let86 let85 let88))
(define-fun let90 () Int (* let89 let36))
(define-fun let91 () Int a_def_1_bit1)
(define-fun let92 () Int b_def_1_bit1)
(define-fun let93 () Int (* let92 let91 let1))
(define-fun let94 () Int (- let93))
(define-fun let95 () Int (+ let92 let91 let94))
(define-fun let96 () Int (* let95 let1))
(define-fun let97 () Int a_def_1_bit0)
(define-fun let98 () Int b_def_1_bit0)
(define-fun let99 () Int (* let98 let97 let1))
(define-fun let100 () Int (- let99))
(define-fun let101 () Int (+ let98 let97 let100))
(define-fun let102 () Int (+ let101 let96 let90 let84 let78 let72 let66 let60))
(define-fun let103 () Bool (= (mod (- let102 let54) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let104 () Bool (= (mod (- let56 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let105 () Bool (= (mod (- let62 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let106 () Bool (= (mod (- let68 let17) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let107 () Bool (= (mod (- let74 let24) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let108 () Bool (= (mod (- let80 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let109 () Bool (= (mod (- let86 let38) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let110 () Bool (= (mod (- let92 let44) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let111 () Bool (= (mod (- let98 let50) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let112 () Bool (and let111 let110 let109 let108 let107 let106 let105 let104))
(define-fun let113 () Bool (= (mod (- let55 let2) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let114 () Bool (= (mod (- let61 let9) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let115 () Bool (= (mod (- let67 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let116 () Bool (= (mod (- let73 let23) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let117 () Bool (= (mod (- let79 let30) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let118 () Bool (= (mod (- let85 let37) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let119 () Bool (= (mod (- let91 let43) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let120 () Bool (= (mod (- let97 let49) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let121 () Bool (and let120 let119 let118 let117 let116 let115 let114 let113))
(define-fun let122 () Bool (and let121 let112))
(define-fun let123 () Bool (=> let122 let103))
(define-fun let124 () Bool (not let123))
(define-fun let97!p () (Poly Int) (PConst a_def_1_bit0))
(define-fun let49!p () (Poly Int) (PConst a_def_2_bit0))
(define-fun let91!p () (Poly Int) (PConst a_def_1_bit1))
(define-fun let43!p () (Poly Int) (PConst a_def_2_bit1))
(define-fun let85!p () (Poly Int) (PConst a_def_1_bit2))
(define-fun let37!p () (Poly Int) (PConst a_def_2_bit2))
(define-fun let79!p () (Poly Int) (PConst a_def_1_bit3))
(define-fun let30!p () (Poly Int) (PConst a_def_2_bit3))
(define-fun let73!p () (Poly Int) (PConst a_def_1_bit4))
(define-fun let23!p () (Poly Int) (PConst a_def_2_bit4))
(define-fun let67!p () (Poly Int) (PConst a_def_1_bit5))
(define-fun let16!p () (Poly Int) (PConst a_def_2_bit5))
(define-fun let61!p () (Poly Int) (PConst a_def_1_bit6))
(define-fun let9!p () (Poly Int) (PConst a_def_2_bit6))
(define-fun let55!p () (Poly Int) (PConst a_def_1_bit7))
(define-fun let2!p () (Poly Int) (PConst a_def_2_bit7))
(define-fun let98!p () (Poly Int) (PConst b_def_1_bit0))
(define-fun let50!p () (Poly Int) (PConst b_def_2_bit0))
(define-fun let92!p () (Poly Int) (PConst b_def_1_bit1))
(define-fun let44!p () (Poly Int) (PConst b_def_2_bit1))
(define-fun let86!p () (Poly Int) (PConst b_def_1_bit2))
(define-fun let38!p () (Poly Int) (PConst b_def_2_bit2))
(define-fun let80!p () (Poly Int) (PConst b_def_1_bit3))
(define-fun let31!p () (Poly Int) (PConst b_def_2_bit3))
(define-fun let74!p () (Poly Int) (PConst b_def_1_bit4))
(define-fun let24!p () (Poly Int) (PConst b_def_2_bit4))
(define-fun let68!p () (Poly Int) (PConst b_def_1_bit5))
(define-fun let17!p () (Poly Int) (PConst b_def_2_bit5))
(define-fun let62!p () (Poly Int) (PConst b_def_1_bit6))
(define-fun let10!p () (Poly Int) (PConst b_def_2_bit6))
(define-fun let56!p () (Poly Int) (PConst b_def_1_bit7))
(define-fun let3!p () (Poly Int) (PConst b_def_2_bit7))
(define-fun let1!p () (Poly Int) (PConst 2))
(define-fun let99!p () (Poly Int) (PMul (PMul let98!p let97!p) let1!p))
(define-fun let100!p () (Poly Int) (PNeg let99!p))
(define-fun let101!p () (Poly Int) (PAdd (PAdd let98!p let97!p) let100!p))
(define-fun let93!p () (Poly Int) (PMul (PMul let92!p let91!p) let1!p))
(define-fun let94!p () (Poly Int) (PNeg let93!p))
(define-fun let95!p () (Poly Int) (PAdd (PAdd let92!p let91!p) let94!p))
(define-fun let96!p () (Poly Int) (PMul let95!p let1!p))
(define-fun let87!p () (Poly Int) (PMul (PMul let86!p let85!p) let1!p))
(define-fun let88!p () (Poly Int) (PNeg let87!p))
(define-fun let89!p () (Poly Int) (PAdd (PAdd let86!p let85!p) let88!p))
(define-fun let36!p () (Poly Int) (PConst 4))
(define-fun let90!p () (Poly Int) (PMul let89!p let36!p))
(define-fun let81!p () (Poly Int) (PMul (PMul let80!p let79!p) let1!p))
(define-fun let82!p () (Poly Int) (PNeg let81!p))
(define-fun let83!p () (Poly Int) (PAdd (PAdd let80!p let79!p) let82!p))
(define-fun let29!p () (Poly Int) (PConst 8))
(define-fun let84!p () (Poly Int) (PMul let83!p let29!p))
(define-fun let75!p () (Poly Int) (PMul (PMul let74!p let73!p) let1!p))
(define-fun let76!p () (Poly Int) (PNeg let75!p))
(define-fun let77!p () (Poly Int) (PAdd (PAdd let74!p let73!p) let76!p))
(define-fun let22!p () (Poly Int) (PConst 16))
(define-fun let78!p () (Poly Int) (PMul let77!p let22!p))
(define-fun let69!p () (Poly Int) (PMul (PMul let68!p let67!p) let1!p))
(define-fun let70!p () (Poly Int) (PNeg let69!p))
(define-fun let71!p () (Poly Int) (PAdd (PAdd let68!p let67!p) let70!p))
(define-fun let15!p () (Poly Int) (PConst 32))
(define-fun let72!p () (Poly Int) (PMul let71!p let15!p))
(define-fun let63!p () (Poly Int) (PMul (PMul let62!p let61!p) let1!p))
(define-fun let64!p () (Poly Int) (PNeg let63!p))
(define-fun let65!p () (Poly Int) (PAdd (PAdd let62!p let61!p) let64!p))
(define-fun let8!p () (Poly Int) (PConst 64))
(define-fun let66!p () (Poly Int) (PMul let65!p let8!p))
(define-fun let57!p () (Poly Int) (PMul (PMul let56!p let55!p) let1!p))
(define-fun let58!p () (Poly Int) (PNeg let57!p))
(define-fun let59!p () (Poly Int) (PAdd (PAdd let56!p let55!p) let58!p))
(define-fun let0!p () (Poly Int) (PConst 128))
(define-fun let60!p () (Poly Int) (PMul let59!p let0!p))
(define-fun let102!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let101!p let96!p) let90!p) let84!p) let78!p) let72!p) let66!p) let60!p))
(define-fun let51!p () (Poly Int) (PMul (PMul let50!p let49!p) let1!p))
(define-fun let52!p () (Poly Int) (PNeg let51!p))
(define-fun let53!p () (Poly Int) (PAdd (PAdd let50!p let49!p) let52!p))
(define-fun let45!p () (Poly Int) (PMul (PMul let44!p let43!p) let1!p))
(define-fun let46!p () (Poly Int) (PNeg let45!p))
(define-fun let47!p () (Poly Int) (PAdd (PAdd let44!p let43!p) let46!p))
(define-fun let48!p () (Poly Int) (PMul let47!p let1!p))
(define-fun let39!p () (Poly Int) (PMul (PMul let38!p let37!p) let1!p))
(define-fun let40!p () (Poly Int) (PNeg let39!p))
(define-fun let41!p () (Poly Int) (PAdd (PAdd let38!p let37!p) let40!p))
(define-fun let42!p () (Poly Int) (PMul let41!p let36!p))
(define-fun let32!p () (Poly Int) (PMul (PMul let31!p let30!p) let1!p))
(define-fun let33!p () (Poly Int) (PNeg let32!p))
(define-fun let34!p () (Poly Int) (PAdd (PAdd let31!p let30!p) let33!p))
(define-fun let35!p () (Poly Int) (PMul let34!p let29!p))
(define-fun let25!p () (Poly Int) (PMul (PMul let24!p let23!p) let1!p))
(define-fun let26!p () (Poly Int) (PNeg let25!p))
(define-fun let27!p () (Poly Int) (PAdd (PAdd let24!p let23!p) let26!p))
(define-fun let28!p () (Poly Int) (PMul let27!p let22!p))
(define-fun let18!p () (Poly Int) (PMul (PMul let17!p let16!p) let1!p))
(define-fun let19!p () (Poly Int) (PNeg let18!p))
(define-fun let20!p () (Poly Int) (PAdd (PAdd let17!p let16!p) let19!p))
(define-fun let21!p () (Poly Int) (PMul let20!p let15!p))
(define-fun let11!p () (Poly Int) (PMul (PMul let10!p let9!p) let1!p))
(define-fun let12!p () (Poly Int) (PNeg let11!p))
(define-fun let13!p () (Poly Int) (PAdd (PAdd let10!p let9!p) let12!p))
(define-fun let14!p () (Poly Int) (PMul let13!p let8!p))
(define-fun let4!p () (Poly Int) (PMul (PMul let3!p let2!p) let1!p))
(define-fun let5!p () (Poly Int) (PNeg let4!p))
(define-fun let6!p () (Poly Int) (PAdd (PAdd let3!p let2!p) let5!p))
(define-fun let7!p () (Poly Int) (PMul let6!p let0!p))
(define-fun let54!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let53!p let48!p) let42!p) let35!p) let28!p) let21!p) let14!p) let7!p))
; native part
(assert (>= a_def_2_bit7 0)) ; native 0
(assert (< a_def_2_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= b_def_2_bit7 0)) ; native 2
(assert (< b_def_2_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= a_def_2_bit6 0)) ; native 4
(assert (< a_def_2_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= b_def_2_bit6 0)) ; native 6
(assert (< b_def_2_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= a_def_2_bit5 0)) ; native 8
(assert (< a_def_2_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= b_def_2_bit5 0)) ; native 10
(assert (< b_def_2_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= a_def_2_bit4 0)) ; native 12
(assert (< a_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= b_def_2_bit4 0)) ; native 14
(assert (< b_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= a_def_2_bit3 0)) ; native 16
(assert (< a_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= b_def_2_bit3 0)) ; native 18
(assert (< b_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= a_def_2_bit2 0)) ; native 20
(assert (< a_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= b_def_2_bit2 0)) ; native 22
(assert (< b_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= a_def_2_bit1 0)) ; native 24
(assert (< a_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= b_def_2_bit1 0)) ; native 26
(assert (< b_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= a_def_2_bit0 0)) ; native 28
(assert (< a_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= b_def_2_bit0 0)) ; native 30
(assert (< b_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= a_def_1_bit7 0)) ; native 32
(assert (< a_def_1_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= b_def_1_bit7 0)) ; native 34
(assert (< b_def_1_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= a_def_1_bit6 0)) ; native 36
(assert (< a_def_1_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= b_def_1_bit6 0)) ; native 38
(assert (< b_def_1_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= a_def_1_bit5 0)) ; native 40
(assert (< a_def_1_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= b_def_1_bit5 0)) ; native 42
(assert (< b_def_1_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= a_def_1_bit4 0)) ; native 44
(assert (< a_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= b_def_1_bit4 0)) ; native 46
(assert (< b_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= a_def_1_bit3 0)) ; native 48
(assert (< a_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= b_def_1_bit3 0)) ; native 50
(assert (< b_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= a_def_1_bit2 0)) ; native 52
(assert (< a_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= b_def_1_bit2 0)) ; native 54
(assert (< b_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= a_def_1_bit1 0)) ; native 56
(assert (< a_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= b_def_1_bit1 0)) ; native 58
(assert (< b_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= a_def_1_bit0 0)) ; native 60
(assert (< a_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= b_def_1_bit0 0)) ; native 62
(assert (< b_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert let120) ; native 64
(assert let119) ; native 65
(assert let118) ; native 66
(assert let117) ; native 67
(assert let116) ; native 68
(assert let115) ; native 69
(assert let114) ; native 70
(assert let113) ; native 71
(assert let111) ; native 72
(assert let110) ; native 73
(assert let109) ; native 74
(assert let108) ; native 75
(assert let107) ; native 76
(assert let106) ; native 77
(assert let105) ; native 78
(assert let104) ; native 79
(assert (not let103)) ; native 80
; algebraic part
(assert (eqmodP1 let97!p let49!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 64
(assert (eqmodP1 let91!p let43!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 65
(assert (eqmodP1 let85!p let37!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 66
(assert (eqmodP1 let79!p let30!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 67
(assert (eqmodP1 let73!p let23!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 68
(assert (eqmodP1 let67!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 69
(assert (eqmodP1 let61!p let9!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 70
(assert (eqmodP1 let55!p let2!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 71
(assert (eqmodP1 let98!p let50!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 72
(assert (eqmodP1 let92!p let44!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 73
(assert (eqmodP1 let86!p let38!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 74
(assert (eqmodP1 let80!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 75
(assert (eqmodP1 let74!p let24!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 76
(assert (eqmodP1 let68!p let17!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 77
(assert (eqmodP1 let62!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 78
(assert (eqmodP1 let56!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 79
(assert (not (eqmodP1 let102!p let54!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 80
(check-sat)
(exit)
