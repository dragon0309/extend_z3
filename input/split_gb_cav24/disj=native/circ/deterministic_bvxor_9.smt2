; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvxor_9.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 18/18/18/18 disj 0/0/0/0 neg 1/1/1/1 other 72/0/72/0; selectors 0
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
(declare-fun a_def_2_bit8 () Int)
(declare-fun b_def_2_bit8 () Int)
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
(declare-fun a_def_1_bit8 () Int)
(declare-fun b_def_1_bit8 () Int)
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
(define-fun let0 () Int 256)
(define-fun let1 () Int 2)
(define-fun let2 () Int a_def_2_bit8)
(define-fun let3 () Int b_def_2_bit8)
(define-fun let4 () Int (* let3 let2 let1))
(define-fun let5 () Int (- let4))
(define-fun let6 () Int (+ let3 let2 let5))
(define-fun let7 () Int (* let6 let0))
(define-fun let8 () Int 128)
(define-fun let9 () Int a_def_2_bit7)
(define-fun let10 () Int b_def_2_bit7)
(define-fun let11 () Int (* let10 let9 let1))
(define-fun let12 () Int (- let11))
(define-fun let13 () Int (+ let10 let9 let12))
(define-fun let14 () Int (* let13 let8))
(define-fun let15 () Int 64)
(define-fun let16 () Int a_def_2_bit6)
(define-fun let17 () Int b_def_2_bit6)
(define-fun let18 () Int (* let17 let16 let1))
(define-fun let19 () Int (- let18))
(define-fun let20 () Int (+ let17 let16 let19))
(define-fun let21 () Int (* let20 let15))
(define-fun let22 () Int 32)
(define-fun let23 () Int a_def_2_bit5)
(define-fun let24 () Int b_def_2_bit5)
(define-fun let25 () Int (* let24 let23 let1))
(define-fun let26 () Int (- let25))
(define-fun let27 () Int (+ let24 let23 let26))
(define-fun let28 () Int (* let27 let22))
(define-fun let29 () Int 16)
(define-fun let30 () Int a_def_2_bit4)
(define-fun let31 () Int b_def_2_bit4)
(define-fun let32 () Int (* let31 let30 let1))
(define-fun let33 () Int (- let32))
(define-fun let34 () Int (+ let31 let30 let33))
(define-fun let35 () Int (* let34 let29))
(define-fun let36 () Int 8)
(define-fun let37 () Int a_def_2_bit3)
(define-fun let38 () Int b_def_2_bit3)
(define-fun let39 () Int (* let38 let37 let1))
(define-fun let40 () Int (- let39))
(define-fun let41 () Int (+ let38 let37 let40))
(define-fun let42 () Int (* let41 let36))
(define-fun let43 () Int 4)
(define-fun let44 () Int a_def_2_bit2)
(define-fun let45 () Int b_def_2_bit2)
(define-fun let46 () Int (* let45 let44 let1))
(define-fun let47 () Int (- let46))
(define-fun let48 () Int (+ let45 let44 let47))
(define-fun let49 () Int (* let48 let43))
(define-fun let50 () Int a_def_2_bit1)
(define-fun let51 () Int b_def_2_bit1)
(define-fun let52 () Int (* let51 let50 let1))
(define-fun let53 () Int (- let52))
(define-fun let54 () Int (+ let51 let50 let53))
(define-fun let55 () Int (* let54 let1))
(define-fun let56 () Int a_def_2_bit0)
(define-fun let57 () Int b_def_2_bit0)
(define-fun let58 () Int (* let57 let56 let1))
(define-fun let59 () Int (- let58))
(define-fun let60 () Int (+ let57 let56 let59))
(define-fun let61 () Int (+ let60 let55 let49 let42 let35 let28 let21 let14 let7))
(define-fun let62 () Int a_def_1_bit8)
(define-fun let63 () Int b_def_1_bit8)
(define-fun let64 () Int (* let63 let62 let1))
(define-fun let65 () Int (- let64))
(define-fun let66 () Int (+ let63 let62 let65))
(define-fun let67 () Int (* let66 let0))
(define-fun let68 () Int a_def_1_bit7)
(define-fun let69 () Int b_def_1_bit7)
(define-fun let70 () Int (* let69 let68 let1))
(define-fun let71 () Int (- let70))
(define-fun let72 () Int (+ let69 let68 let71))
(define-fun let73 () Int (* let72 let8))
(define-fun let74 () Int a_def_1_bit6)
(define-fun let75 () Int b_def_1_bit6)
(define-fun let76 () Int (* let75 let74 let1))
(define-fun let77 () Int (- let76))
(define-fun let78 () Int (+ let75 let74 let77))
(define-fun let79 () Int (* let78 let15))
(define-fun let80 () Int a_def_1_bit5)
(define-fun let81 () Int b_def_1_bit5)
(define-fun let82 () Int (* let81 let80 let1))
(define-fun let83 () Int (- let82))
(define-fun let84 () Int (+ let81 let80 let83))
(define-fun let85 () Int (* let84 let22))
(define-fun let86 () Int a_def_1_bit4)
(define-fun let87 () Int b_def_1_bit4)
(define-fun let88 () Int (* let87 let86 let1))
(define-fun let89 () Int (- let88))
(define-fun let90 () Int (+ let87 let86 let89))
(define-fun let91 () Int (* let90 let29))
(define-fun let92 () Int a_def_1_bit3)
(define-fun let93 () Int b_def_1_bit3)
(define-fun let94 () Int (* let93 let92 let1))
(define-fun let95 () Int (- let94))
(define-fun let96 () Int (+ let93 let92 let95))
(define-fun let97 () Int (* let96 let36))
(define-fun let98 () Int a_def_1_bit2)
(define-fun let99 () Int b_def_1_bit2)
(define-fun let100 () Int (* let99 let98 let1))
(define-fun let101 () Int (- let100))
(define-fun let102 () Int (+ let99 let98 let101))
(define-fun let103 () Int (* let102 let43))
(define-fun let104 () Int a_def_1_bit1)
(define-fun let105 () Int b_def_1_bit1)
(define-fun let106 () Int (* let105 let104 let1))
(define-fun let107 () Int (- let106))
(define-fun let108 () Int (+ let105 let104 let107))
(define-fun let109 () Int (* let108 let1))
(define-fun let110 () Int a_def_1_bit0)
(define-fun let111 () Int b_def_1_bit0)
(define-fun let112 () Int (* let111 let110 let1))
(define-fun let113 () Int (- let112))
(define-fun let114 () Int (+ let111 let110 let113))
(define-fun let115 () Int (+ let114 let109 let103 let97 let91 let85 let79 let73 let67))
(define-fun let116 () Bool (= (mod (- let115 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let117 () Bool (= (mod (- let63 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let118 () Bool (= (mod (- let69 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let119 () Bool (= (mod (- let75 let17) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let120 () Bool (= (mod (- let81 let24) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let121 () Bool (= (mod (- let87 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let122 () Bool (= (mod (- let93 let38) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let123 () Bool (= (mod (- let99 let45) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let124 () Bool (= (mod (- let105 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let125 () Bool (= (mod (- let111 let57) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let126 () Bool (and let125 let124 let123 let122 let121 let120 let119 let118 let117))
(define-fun let127 () Bool (= (mod (- let62 let2) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let128 () Bool (= (mod (- let68 let9) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let129 () Bool (= (mod (- let74 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let130 () Bool (= (mod (- let80 let23) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let131 () Bool (= (mod (- let86 let30) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let132 () Bool (= (mod (- let92 let37) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let133 () Bool (= (mod (- let98 let44) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let134 () Bool (= (mod (- let104 let50) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let135 () Bool (= (mod (- let110 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let136 () Bool (and let135 let134 let133 let132 let131 let130 let129 let128 let127))
(define-fun let137 () Bool (and let136 let126))
(define-fun let138 () Bool (=> let137 let116))
(define-fun let139 () Bool (not let138))
(define-fun let110!p () (Poly Int) (PConst a_def_1_bit0))
(define-fun let56!p () (Poly Int) (PConst a_def_2_bit0))
(define-fun let104!p () (Poly Int) (PConst a_def_1_bit1))
(define-fun let50!p () (Poly Int) (PConst a_def_2_bit1))
(define-fun let98!p () (Poly Int) (PConst a_def_1_bit2))
(define-fun let44!p () (Poly Int) (PConst a_def_2_bit2))
(define-fun let92!p () (Poly Int) (PConst a_def_1_bit3))
(define-fun let37!p () (Poly Int) (PConst a_def_2_bit3))
(define-fun let86!p () (Poly Int) (PConst a_def_1_bit4))
(define-fun let30!p () (Poly Int) (PConst a_def_2_bit4))
(define-fun let80!p () (Poly Int) (PConst a_def_1_bit5))
(define-fun let23!p () (Poly Int) (PConst a_def_2_bit5))
(define-fun let74!p () (Poly Int) (PConst a_def_1_bit6))
(define-fun let16!p () (Poly Int) (PConst a_def_2_bit6))
(define-fun let68!p () (Poly Int) (PConst a_def_1_bit7))
(define-fun let9!p () (Poly Int) (PConst a_def_2_bit7))
(define-fun let62!p () (Poly Int) (PConst a_def_1_bit8))
(define-fun let2!p () (Poly Int) (PConst a_def_2_bit8))
(define-fun let111!p () (Poly Int) (PConst b_def_1_bit0))
(define-fun let57!p () (Poly Int) (PConst b_def_2_bit0))
(define-fun let105!p () (Poly Int) (PConst b_def_1_bit1))
(define-fun let51!p () (Poly Int) (PConst b_def_2_bit1))
(define-fun let99!p () (Poly Int) (PConst b_def_1_bit2))
(define-fun let45!p () (Poly Int) (PConst b_def_2_bit2))
(define-fun let93!p () (Poly Int) (PConst b_def_1_bit3))
(define-fun let38!p () (Poly Int) (PConst b_def_2_bit3))
(define-fun let87!p () (Poly Int) (PConst b_def_1_bit4))
(define-fun let31!p () (Poly Int) (PConst b_def_2_bit4))
(define-fun let81!p () (Poly Int) (PConst b_def_1_bit5))
(define-fun let24!p () (Poly Int) (PConst b_def_2_bit5))
(define-fun let75!p () (Poly Int) (PConst b_def_1_bit6))
(define-fun let17!p () (Poly Int) (PConst b_def_2_bit6))
(define-fun let69!p () (Poly Int) (PConst b_def_1_bit7))
(define-fun let10!p () (Poly Int) (PConst b_def_2_bit7))
(define-fun let63!p () (Poly Int) (PConst b_def_1_bit8))
(define-fun let3!p () (Poly Int) (PConst b_def_2_bit8))
(define-fun let1!p () (Poly Int) (PConst 2))
(define-fun let112!p () (Poly Int) (PMul (PMul let111!p let110!p) let1!p))
(define-fun let113!p () (Poly Int) (PNeg let112!p))
(define-fun let114!p () (Poly Int) (PAdd (PAdd let111!p let110!p) let113!p))
(define-fun let106!p () (Poly Int) (PMul (PMul let105!p let104!p) let1!p))
(define-fun let107!p () (Poly Int) (PNeg let106!p))
(define-fun let108!p () (Poly Int) (PAdd (PAdd let105!p let104!p) let107!p))
(define-fun let109!p () (Poly Int) (PMul let108!p let1!p))
(define-fun let100!p () (Poly Int) (PMul (PMul let99!p let98!p) let1!p))
(define-fun let101!p () (Poly Int) (PNeg let100!p))
(define-fun let102!p () (Poly Int) (PAdd (PAdd let99!p let98!p) let101!p))
(define-fun let43!p () (Poly Int) (PConst 4))
(define-fun let103!p () (Poly Int) (PMul let102!p let43!p))
(define-fun let94!p () (Poly Int) (PMul (PMul let93!p let92!p) let1!p))
(define-fun let95!p () (Poly Int) (PNeg let94!p))
(define-fun let96!p () (Poly Int) (PAdd (PAdd let93!p let92!p) let95!p))
(define-fun let36!p () (Poly Int) (PConst 8))
(define-fun let97!p () (Poly Int) (PMul let96!p let36!p))
(define-fun let88!p () (Poly Int) (PMul (PMul let87!p let86!p) let1!p))
(define-fun let89!p () (Poly Int) (PNeg let88!p))
(define-fun let90!p () (Poly Int) (PAdd (PAdd let87!p let86!p) let89!p))
(define-fun let29!p () (Poly Int) (PConst 16))
(define-fun let91!p () (Poly Int) (PMul let90!p let29!p))
(define-fun let82!p () (Poly Int) (PMul (PMul let81!p let80!p) let1!p))
(define-fun let83!p () (Poly Int) (PNeg let82!p))
(define-fun let84!p () (Poly Int) (PAdd (PAdd let81!p let80!p) let83!p))
(define-fun let22!p () (Poly Int) (PConst 32))
(define-fun let85!p () (Poly Int) (PMul let84!p let22!p))
(define-fun let76!p () (Poly Int) (PMul (PMul let75!p let74!p) let1!p))
(define-fun let77!p () (Poly Int) (PNeg let76!p))
(define-fun let78!p () (Poly Int) (PAdd (PAdd let75!p let74!p) let77!p))
(define-fun let15!p () (Poly Int) (PConst 64))
(define-fun let79!p () (Poly Int) (PMul let78!p let15!p))
(define-fun let70!p () (Poly Int) (PMul (PMul let69!p let68!p) let1!p))
(define-fun let71!p () (Poly Int) (PNeg let70!p))
(define-fun let72!p () (Poly Int) (PAdd (PAdd let69!p let68!p) let71!p))
(define-fun let8!p () (Poly Int) (PConst 128))
(define-fun let73!p () (Poly Int) (PMul let72!p let8!p))
(define-fun let64!p () (Poly Int) (PMul (PMul let63!p let62!p) let1!p))
(define-fun let65!p () (Poly Int) (PNeg let64!p))
(define-fun let66!p () (Poly Int) (PAdd (PAdd let63!p let62!p) let65!p))
(define-fun let0!p () (Poly Int) (PConst 256))
(define-fun let67!p () (Poly Int) (PMul let66!p let0!p))
(define-fun let115!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let114!p let109!p) let103!p) let97!p) let91!p) let85!p) let79!p) let73!p) let67!p))
(define-fun let58!p () (Poly Int) (PMul (PMul let57!p let56!p) let1!p))
(define-fun let59!p () (Poly Int) (PNeg let58!p))
(define-fun let60!p () (Poly Int) (PAdd (PAdd let57!p let56!p) let59!p))
(define-fun let52!p () (Poly Int) (PMul (PMul let51!p let50!p) let1!p))
(define-fun let53!p () (Poly Int) (PNeg let52!p))
(define-fun let54!p () (Poly Int) (PAdd (PAdd let51!p let50!p) let53!p))
(define-fun let55!p () (Poly Int) (PMul let54!p let1!p))
(define-fun let46!p () (Poly Int) (PMul (PMul let45!p let44!p) let1!p))
(define-fun let47!p () (Poly Int) (PNeg let46!p))
(define-fun let48!p () (Poly Int) (PAdd (PAdd let45!p let44!p) let47!p))
(define-fun let49!p () (Poly Int) (PMul let48!p let43!p))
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
(define-fun let61!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let60!p let55!p) let49!p) let42!p) let35!p) let28!p) let21!p) let14!p) let7!p))
; native part
(assert (>= a_def_2_bit8 0)) ; native 0
(assert (< a_def_2_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= b_def_2_bit8 0)) ; native 2
(assert (< b_def_2_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= a_def_2_bit7 0)) ; native 4
(assert (< a_def_2_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= b_def_2_bit7 0)) ; native 6
(assert (< b_def_2_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= a_def_2_bit6 0)) ; native 8
(assert (< a_def_2_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= b_def_2_bit6 0)) ; native 10
(assert (< b_def_2_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= a_def_2_bit5 0)) ; native 12
(assert (< a_def_2_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= b_def_2_bit5 0)) ; native 14
(assert (< b_def_2_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= a_def_2_bit4 0)) ; native 16
(assert (< a_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= b_def_2_bit4 0)) ; native 18
(assert (< b_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= a_def_2_bit3 0)) ; native 20
(assert (< a_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= b_def_2_bit3 0)) ; native 22
(assert (< b_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= a_def_2_bit2 0)) ; native 24
(assert (< a_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= b_def_2_bit2 0)) ; native 26
(assert (< b_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= a_def_2_bit1 0)) ; native 28
(assert (< a_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= b_def_2_bit1 0)) ; native 30
(assert (< b_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= a_def_2_bit0 0)) ; native 32
(assert (< a_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= b_def_2_bit0 0)) ; native 34
(assert (< b_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= a_def_1_bit8 0)) ; native 36
(assert (< a_def_1_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= b_def_1_bit8 0)) ; native 38
(assert (< b_def_1_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= a_def_1_bit7 0)) ; native 40
(assert (< a_def_1_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= b_def_1_bit7 0)) ; native 42
(assert (< b_def_1_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= a_def_1_bit6 0)) ; native 44
(assert (< a_def_1_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= b_def_1_bit6 0)) ; native 46
(assert (< b_def_1_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= a_def_1_bit5 0)) ; native 48
(assert (< a_def_1_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= b_def_1_bit5 0)) ; native 50
(assert (< b_def_1_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= a_def_1_bit4 0)) ; native 52
(assert (< a_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= b_def_1_bit4 0)) ; native 54
(assert (< b_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= a_def_1_bit3 0)) ; native 56
(assert (< a_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= b_def_1_bit3 0)) ; native 58
(assert (< b_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= a_def_1_bit2 0)) ; native 60
(assert (< a_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= b_def_1_bit2 0)) ; native 62
(assert (< b_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= a_def_1_bit1 0)) ; native 64
(assert (< a_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= b_def_1_bit1 0)) ; native 66
(assert (< b_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= a_def_1_bit0 0)) ; native 68
(assert (< a_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= b_def_1_bit0 0)) ; native 70
(assert (< b_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert let135) ; native 72
(assert let134) ; native 73
(assert let133) ; native 74
(assert let132) ; native 75
(assert let131) ; native 76
(assert let130) ; native 77
(assert let129) ; native 78
(assert let128) ; native 79
(assert let127) ; native 80
(assert let125) ; native 81
(assert let124) ; native 82
(assert let123) ; native 83
(assert let122) ; native 84
(assert let121) ; native 85
(assert let120) ; native 86
(assert let119) ; native 87
(assert let118) ; native 88
(assert let117) ; native 89
(assert (not let116)) ; native 90
; algebraic part
(assert (eqmodP1 let110!p let56!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 72
(assert (eqmodP1 let104!p let50!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 73
(assert (eqmodP1 let98!p let44!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 74
(assert (eqmodP1 let92!p let37!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 75
(assert (eqmodP1 let86!p let30!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 76
(assert (eqmodP1 let80!p let23!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 77
(assert (eqmodP1 let74!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 78
(assert (eqmodP1 let68!p let9!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 79
(assert (eqmodP1 let62!p let2!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 80
(assert (eqmodP1 let111!p let57!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 81
(assert (eqmodP1 let105!p let51!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 82
(assert (eqmodP1 let99!p let45!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 83
(assert (eqmodP1 let93!p let38!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 84
(assert (eqmodP1 let87!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 85
(assert (eqmodP1 let81!p let24!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 86
(assert (eqmodP1 let75!p let17!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 87
(assert (eqmodP1 let69!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 88
(assert (eqmodP1 let63!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 89
(assert (not (eqmodP1 let115!p let61!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 90
(check-sat)
(exit)
