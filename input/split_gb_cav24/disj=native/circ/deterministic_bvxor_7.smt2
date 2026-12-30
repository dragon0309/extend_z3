; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvxor_7.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 14/14/14/14 disj 0/0/0/0 neg 1/1/1/1 other 56/0/56/0; selectors 0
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
(define-fun let0 () Int 64)
(define-fun let1 () Int 2)
(define-fun let2 () Int a_def_2_bit6)
(define-fun let3 () Int b_def_2_bit6)
(define-fun let4 () Int (* let3 let2 let1))
(define-fun let5 () Int (- let4))
(define-fun let6 () Int (+ let3 let2 let5))
(define-fun let7 () Int (* let6 let0))
(define-fun let8 () Int 32)
(define-fun let9 () Int a_def_2_bit5)
(define-fun let10 () Int b_def_2_bit5)
(define-fun let11 () Int (* let10 let9 let1))
(define-fun let12 () Int (- let11))
(define-fun let13 () Int (+ let10 let9 let12))
(define-fun let14 () Int (* let13 let8))
(define-fun let15 () Int 16)
(define-fun let16 () Int a_def_2_bit4)
(define-fun let17 () Int b_def_2_bit4)
(define-fun let18 () Int (* let17 let16 let1))
(define-fun let19 () Int (- let18))
(define-fun let20 () Int (+ let17 let16 let19))
(define-fun let21 () Int (* let20 let15))
(define-fun let22 () Int 8)
(define-fun let23 () Int a_def_2_bit3)
(define-fun let24 () Int b_def_2_bit3)
(define-fun let25 () Int (* let24 let23 let1))
(define-fun let26 () Int (- let25))
(define-fun let27 () Int (+ let24 let23 let26))
(define-fun let28 () Int (* let27 let22))
(define-fun let29 () Int 4)
(define-fun let30 () Int a_def_2_bit2)
(define-fun let31 () Int b_def_2_bit2)
(define-fun let32 () Int (* let31 let30 let1))
(define-fun let33 () Int (- let32))
(define-fun let34 () Int (+ let31 let30 let33))
(define-fun let35 () Int (* let34 let29))
(define-fun let36 () Int a_def_2_bit1)
(define-fun let37 () Int b_def_2_bit1)
(define-fun let38 () Int (* let37 let36 let1))
(define-fun let39 () Int (- let38))
(define-fun let40 () Int (+ let37 let36 let39))
(define-fun let41 () Int (* let40 let1))
(define-fun let42 () Int a_def_2_bit0)
(define-fun let43 () Int b_def_2_bit0)
(define-fun let44 () Int (* let43 let42 let1))
(define-fun let45 () Int (- let44))
(define-fun let46 () Int (+ let43 let42 let45))
(define-fun let47 () Int (+ let46 let41 let35 let28 let21 let14 let7))
(define-fun let48 () Int a_def_1_bit6)
(define-fun let49 () Int b_def_1_bit6)
(define-fun let50 () Int (* let49 let48 let1))
(define-fun let51 () Int (- let50))
(define-fun let52 () Int (+ let49 let48 let51))
(define-fun let53 () Int (* let52 let0))
(define-fun let54 () Int a_def_1_bit5)
(define-fun let55 () Int b_def_1_bit5)
(define-fun let56 () Int (* let55 let54 let1))
(define-fun let57 () Int (- let56))
(define-fun let58 () Int (+ let55 let54 let57))
(define-fun let59 () Int (* let58 let8))
(define-fun let60 () Int a_def_1_bit4)
(define-fun let61 () Int b_def_1_bit4)
(define-fun let62 () Int (* let61 let60 let1))
(define-fun let63 () Int (- let62))
(define-fun let64 () Int (+ let61 let60 let63))
(define-fun let65 () Int (* let64 let15))
(define-fun let66 () Int a_def_1_bit3)
(define-fun let67 () Int b_def_1_bit3)
(define-fun let68 () Int (* let67 let66 let1))
(define-fun let69 () Int (- let68))
(define-fun let70 () Int (+ let67 let66 let69))
(define-fun let71 () Int (* let70 let22))
(define-fun let72 () Int a_def_1_bit2)
(define-fun let73 () Int b_def_1_bit2)
(define-fun let74 () Int (* let73 let72 let1))
(define-fun let75 () Int (- let74))
(define-fun let76 () Int (+ let73 let72 let75))
(define-fun let77 () Int (* let76 let29))
(define-fun let78 () Int a_def_1_bit1)
(define-fun let79 () Int b_def_1_bit1)
(define-fun let80 () Int (* let79 let78 let1))
(define-fun let81 () Int (- let80))
(define-fun let82 () Int (+ let79 let78 let81))
(define-fun let83 () Int (* let82 let1))
(define-fun let84 () Int a_def_1_bit0)
(define-fun let85 () Int b_def_1_bit0)
(define-fun let86 () Int (* let85 let84 let1))
(define-fun let87 () Int (- let86))
(define-fun let88 () Int (+ let85 let84 let87))
(define-fun let89 () Int (+ let88 let83 let77 let71 let65 let59 let53))
(define-fun let90 () Bool (= (mod (- let89 let47) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let91 () Bool (= (mod (- let49 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let92 () Bool (= (mod (- let55 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let93 () Bool (= (mod (- let61 let17) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let94 () Bool (= (mod (- let67 let24) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let95 () Bool (= (mod (- let73 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let96 () Bool (= (mod (- let79 let37) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let97 () Bool (= (mod (- let85 let43) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let98 () Bool (and let97 let96 let95 let94 let93 let92 let91))
(define-fun let99 () Bool (= (mod (- let48 let2) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let100 () Bool (= (mod (- let54 let9) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let101 () Bool (= (mod (- let60 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let102 () Bool (= (mod (- let66 let23) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let103 () Bool (= (mod (- let72 let30) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let104 () Bool (= (mod (- let78 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let105 () Bool (= (mod (- let84 let42) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let106 () Bool (and let105 let104 let103 let102 let101 let100 let99))
(define-fun let107 () Bool (and let106 let98))
(define-fun let108 () Bool (=> let107 let90))
(define-fun let109 () Bool (not let108))
(define-fun let84!p () (Poly Int) (PConst a_def_1_bit0))
(define-fun let42!p () (Poly Int) (PConst a_def_2_bit0))
(define-fun let78!p () (Poly Int) (PConst a_def_1_bit1))
(define-fun let36!p () (Poly Int) (PConst a_def_2_bit1))
(define-fun let72!p () (Poly Int) (PConst a_def_1_bit2))
(define-fun let30!p () (Poly Int) (PConst a_def_2_bit2))
(define-fun let66!p () (Poly Int) (PConst a_def_1_bit3))
(define-fun let23!p () (Poly Int) (PConst a_def_2_bit3))
(define-fun let60!p () (Poly Int) (PConst a_def_1_bit4))
(define-fun let16!p () (Poly Int) (PConst a_def_2_bit4))
(define-fun let54!p () (Poly Int) (PConst a_def_1_bit5))
(define-fun let9!p () (Poly Int) (PConst a_def_2_bit5))
(define-fun let48!p () (Poly Int) (PConst a_def_1_bit6))
(define-fun let2!p () (Poly Int) (PConst a_def_2_bit6))
(define-fun let85!p () (Poly Int) (PConst b_def_1_bit0))
(define-fun let43!p () (Poly Int) (PConst b_def_2_bit0))
(define-fun let79!p () (Poly Int) (PConst b_def_1_bit1))
(define-fun let37!p () (Poly Int) (PConst b_def_2_bit1))
(define-fun let73!p () (Poly Int) (PConst b_def_1_bit2))
(define-fun let31!p () (Poly Int) (PConst b_def_2_bit2))
(define-fun let67!p () (Poly Int) (PConst b_def_1_bit3))
(define-fun let24!p () (Poly Int) (PConst b_def_2_bit3))
(define-fun let61!p () (Poly Int) (PConst b_def_1_bit4))
(define-fun let17!p () (Poly Int) (PConst b_def_2_bit4))
(define-fun let55!p () (Poly Int) (PConst b_def_1_bit5))
(define-fun let10!p () (Poly Int) (PConst b_def_2_bit5))
(define-fun let49!p () (Poly Int) (PConst b_def_1_bit6))
(define-fun let3!p () (Poly Int) (PConst b_def_2_bit6))
(define-fun let1!p () (Poly Int) (PConst 2))
(define-fun let86!p () (Poly Int) (PMul (PMul let85!p let84!p) let1!p))
(define-fun let87!p () (Poly Int) (PNeg let86!p))
(define-fun let88!p () (Poly Int) (PAdd (PAdd let85!p let84!p) let87!p))
(define-fun let80!p () (Poly Int) (PMul (PMul let79!p let78!p) let1!p))
(define-fun let81!p () (Poly Int) (PNeg let80!p))
(define-fun let82!p () (Poly Int) (PAdd (PAdd let79!p let78!p) let81!p))
(define-fun let83!p () (Poly Int) (PMul let82!p let1!p))
(define-fun let74!p () (Poly Int) (PMul (PMul let73!p let72!p) let1!p))
(define-fun let75!p () (Poly Int) (PNeg let74!p))
(define-fun let76!p () (Poly Int) (PAdd (PAdd let73!p let72!p) let75!p))
(define-fun let29!p () (Poly Int) (PConst 4))
(define-fun let77!p () (Poly Int) (PMul let76!p let29!p))
(define-fun let68!p () (Poly Int) (PMul (PMul let67!p let66!p) let1!p))
(define-fun let69!p () (Poly Int) (PNeg let68!p))
(define-fun let70!p () (Poly Int) (PAdd (PAdd let67!p let66!p) let69!p))
(define-fun let22!p () (Poly Int) (PConst 8))
(define-fun let71!p () (Poly Int) (PMul let70!p let22!p))
(define-fun let62!p () (Poly Int) (PMul (PMul let61!p let60!p) let1!p))
(define-fun let63!p () (Poly Int) (PNeg let62!p))
(define-fun let64!p () (Poly Int) (PAdd (PAdd let61!p let60!p) let63!p))
(define-fun let15!p () (Poly Int) (PConst 16))
(define-fun let65!p () (Poly Int) (PMul let64!p let15!p))
(define-fun let56!p () (Poly Int) (PMul (PMul let55!p let54!p) let1!p))
(define-fun let57!p () (Poly Int) (PNeg let56!p))
(define-fun let58!p () (Poly Int) (PAdd (PAdd let55!p let54!p) let57!p))
(define-fun let8!p () (Poly Int) (PConst 32))
(define-fun let59!p () (Poly Int) (PMul let58!p let8!p))
(define-fun let50!p () (Poly Int) (PMul (PMul let49!p let48!p) let1!p))
(define-fun let51!p () (Poly Int) (PNeg let50!p))
(define-fun let52!p () (Poly Int) (PAdd (PAdd let49!p let48!p) let51!p))
(define-fun let0!p () (Poly Int) (PConst 64))
(define-fun let53!p () (Poly Int) (PMul let52!p let0!p))
(define-fun let89!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let88!p let83!p) let77!p) let71!p) let65!p) let59!p) let53!p))
(define-fun let44!p () (Poly Int) (PMul (PMul let43!p let42!p) let1!p))
(define-fun let45!p () (Poly Int) (PNeg let44!p))
(define-fun let46!p () (Poly Int) (PAdd (PAdd let43!p let42!p) let45!p))
(define-fun let38!p () (Poly Int) (PMul (PMul let37!p let36!p) let1!p))
(define-fun let39!p () (Poly Int) (PNeg let38!p))
(define-fun let40!p () (Poly Int) (PAdd (PAdd let37!p let36!p) let39!p))
(define-fun let41!p () (Poly Int) (PMul let40!p let1!p))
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
(define-fun let47!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let46!p let41!p) let35!p) let28!p) let21!p) let14!p) let7!p))
; native part
(assert (>= a_def_2_bit6 0)) ; native 0
(assert (< a_def_2_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= b_def_2_bit6 0)) ; native 2
(assert (< b_def_2_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= a_def_2_bit5 0)) ; native 4
(assert (< a_def_2_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= b_def_2_bit5 0)) ; native 6
(assert (< b_def_2_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= a_def_2_bit4 0)) ; native 8
(assert (< a_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= b_def_2_bit4 0)) ; native 10
(assert (< b_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= a_def_2_bit3 0)) ; native 12
(assert (< a_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= b_def_2_bit3 0)) ; native 14
(assert (< b_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= a_def_2_bit2 0)) ; native 16
(assert (< a_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= b_def_2_bit2 0)) ; native 18
(assert (< b_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= a_def_2_bit1 0)) ; native 20
(assert (< a_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= b_def_2_bit1 0)) ; native 22
(assert (< b_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= a_def_2_bit0 0)) ; native 24
(assert (< a_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= b_def_2_bit0 0)) ; native 26
(assert (< b_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= a_def_1_bit6 0)) ; native 28
(assert (< a_def_1_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= b_def_1_bit6 0)) ; native 30
(assert (< b_def_1_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= a_def_1_bit5 0)) ; native 32
(assert (< a_def_1_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= b_def_1_bit5 0)) ; native 34
(assert (< b_def_1_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= a_def_1_bit4 0)) ; native 36
(assert (< a_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= b_def_1_bit4 0)) ; native 38
(assert (< b_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= a_def_1_bit3 0)) ; native 40
(assert (< a_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= b_def_1_bit3 0)) ; native 42
(assert (< b_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= a_def_1_bit2 0)) ; native 44
(assert (< a_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= b_def_1_bit2 0)) ; native 46
(assert (< b_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= a_def_1_bit1 0)) ; native 48
(assert (< a_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= b_def_1_bit1 0)) ; native 50
(assert (< b_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= a_def_1_bit0 0)) ; native 52
(assert (< a_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= b_def_1_bit0 0)) ; native 54
(assert (< b_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert let105) ; native 56
(assert let104) ; native 57
(assert let103) ; native 58
(assert let102) ; native 59
(assert let101) ; native 60
(assert let100) ; native 61
(assert let99) ; native 62
(assert let97) ; native 63
(assert let96) ; native 64
(assert let95) ; native 65
(assert let94) ; native 66
(assert let93) ; native 67
(assert let92) ; native 68
(assert let91) ; native 69
(assert (not let90)) ; native 70
; algebraic part
(assert (eqmodP1 let84!p let42!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 56
(assert (eqmodP1 let78!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 57
(assert (eqmodP1 let72!p let30!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 58
(assert (eqmodP1 let66!p let23!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 59
(assert (eqmodP1 let60!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 60
(assert (eqmodP1 let54!p let9!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 61
(assert (eqmodP1 let48!p let2!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 62
(assert (eqmodP1 let85!p let43!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 63
(assert (eqmodP1 let79!p let37!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 64
(assert (eqmodP1 let73!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 65
(assert (eqmodP1 let67!p let24!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 66
(assert (eqmodP1 let61!p let17!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 67
(assert (eqmodP1 let55!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 68
(assert (eqmodP1 let49!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 69
(assert (not (eqmodP1 let89!p let47!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 70
(check-sat)
(exit)
