; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvor_4.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 8/8/8/8 disj 0/0/0/0 neg 1/1/1/1 other 32/0/32/0; selectors 0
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
(declare-fun b_def_2_bit3 () Int)
(declare-fun a_def_2_bit3 () Int)
(declare-fun b_def_2_bit2 () Int)
(declare-fun a_def_2_bit2 () Int)
(declare-fun b_def_2_bit1 () Int)
(declare-fun a_def_2_bit1 () Int)
(declare-fun b_def_2_bit0 () Int)
(declare-fun a_def_2_bit0 () Int)
(declare-fun b_def_1_bit3 () Int)
(declare-fun a_def_1_bit3 () Int)
(declare-fun b_def_1_bit2 () Int)
(declare-fun a_def_1_bit2 () Int)
(declare-fun b_def_1_bit1 () Int)
(declare-fun a_def_1_bit1 () Int)
(declare-fun b_def_1_bit0 () Int)
(declare-fun a_def_1_bit0 () Int)
(define-fun let0 () Int 8)
(define-fun let1 () Int 1)
(define-fun let2 () Int b_def_2_bit3)
(define-fun let3 () Int (- let2))
(define-fun let4 () Int (+ let3 let1))
(define-fun let5 () Int a_def_2_bit3)
(define-fun let6 () Int (- let5))
(define-fun let7 () Int (+ let6 let1))
(define-fun let8 () Int (* let7 let4))
(define-fun let9 () Int (- let8))
(define-fun let10 () Int (+ let9 let1))
(define-fun let11 () Int (* let10 let0))
(define-fun let12 () Int 4)
(define-fun let13 () Int b_def_2_bit2)
(define-fun let14 () Int (- let13))
(define-fun let15 () Int (+ let14 let1))
(define-fun let16 () Int a_def_2_bit2)
(define-fun let17 () Int (- let16))
(define-fun let18 () Int (+ let17 let1))
(define-fun let19 () Int (* let18 let15))
(define-fun let20 () Int (- let19))
(define-fun let21 () Int (+ let20 let1))
(define-fun let22 () Int (* let21 let12))
(define-fun let23 () Int 2)
(define-fun let24 () Int b_def_2_bit1)
(define-fun let25 () Int (- let24))
(define-fun let26 () Int (+ let25 let1))
(define-fun let27 () Int a_def_2_bit1)
(define-fun let28 () Int (- let27))
(define-fun let29 () Int (+ let28 let1))
(define-fun let30 () Int (* let29 let26))
(define-fun let31 () Int (- let30))
(define-fun let32 () Int (+ let31 let1))
(define-fun let33 () Int (* let32 let23))
(define-fun let34 () Int b_def_2_bit0)
(define-fun let35 () Int (- let34))
(define-fun let36 () Int (+ let35 let1))
(define-fun let37 () Int a_def_2_bit0)
(define-fun let38 () Int (- let37))
(define-fun let39 () Int (+ let38 let1))
(define-fun let40 () Int (* let39 let36))
(define-fun let41 () Int (- let40))
(define-fun let42 () Int (+ let41 let1))
(define-fun let43 () Int (+ let42 let33 let22 let11))
(define-fun let44 () Int b_def_1_bit3)
(define-fun let45 () Int (- let44))
(define-fun let46 () Int (+ let45 let1))
(define-fun let47 () Int a_def_1_bit3)
(define-fun let48 () Int (- let47))
(define-fun let49 () Int (+ let48 let1))
(define-fun let50 () Int (* let49 let46))
(define-fun let51 () Int (- let50))
(define-fun let52 () Int (+ let51 let1))
(define-fun let53 () Int (* let52 let0))
(define-fun let54 () Int b_def_1_bit2)
(define-fun let55 () Int (- let54))
(define-fun let56 () Int (+ let55 let1))
(define-fun let57 () Int a_def_1_bit2)
(define-fun let58 () Int (- let57))
(define-fun let59 () Int (+ let58 let1))
(define-fun let60 () Int (* let59 let56))
(define-fun let61 () Int (- let60))
(define-fun let62 () Int (+ let61 let1))
(define-fun let63 () Int (* let62 let12))
(define-fun let64 () Int b_def_1_bit1)
(define-fun let65 () Int (- let64))
(define-fun let66 () Int (+ let65 let1))
(define-fun let67 () Int a_def_1_bit1)
(define-fun let68 () Int (- let67))
(define-fun let69 () Int (+ let68 let1))
(define-fun let70 () Int (* let69 let66))
(define-fun let71 () Int (- let70))
(define-fun let72 () Int (+ let71 let1))
(define-fun let73 () Int (* let72 let23))
(define-fun let74 () Int b_def_1_bit0)
(define-fun let75 () Int (- let74))
(define-fun let76 () Int (+ let75 let1))
(define-fun let77 () Int a_def_1_bit0)
(define-fun let78 () Int (- let77))
(define-fun let79 () Int (+ let78 let1))
(define-fun let80 () Int (* let79 let76))
(define-fun let81 () Int (- let80))
(define-fun let82 () Int (+ let81 let1))
(define-fun let83 () Int (+ let82 let73 let63 let53))
(define-fun let84 () Bool (= (mod (- let83 let43) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let85 () Bool (= (mod (- let44 let2) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let86 () Bool (= (mod (- let54 let13) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let87 () Bool (= (mod (- let64 let24) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let88 () Bool (= (mod (- let74 let34) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let89 () Bool (and let88 let87 let86 let85))
(define-fun let90 () Bool (= (mod (- let47 let5) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let91 () Bool (= (mod (- let57 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let92 () Bool (= (mod (- let67 let27) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let93 () Bool (= (mod (- let77 let37) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let94 () Bool (and let93 let92 let91 let90))
(define-fun let95 () Bool (and let94 let89))
(define-fun let96 () Bool (=> let95 let84))
(define-fun let97 () Bool (not let96))
(define-fun let77!p () (Poly Int) (PConst a_def_1_bit0))
(define-fun let37!p () (Poly Int) (PConst a_def_2_bit0))
(define-fun let67!p () (Poly Int) (PConst a_def_1_bit1))
(define-fun let27!p () (Poly Int) (PConst a_def_2_bit1))
(define-fun let57!p () (Poly Int) (PConst a_def_1_bit2))
(define-fun let16!p () (Poly Int) (PConst a_def_2_bit2))
(define-fun let47!p () (Poly Int) (PConst a_def_1_bit3))
(define-fun let5!p () (Poly Int) (PConst a_def_2_bit3))
(define-fun let74!p () (Poly Int) (PConst b_def_1_bit0))
(define-fun let34!p () (Poly Int) (PConst b_def_2_bit0))
(define-fun let64!p () (Poly Int) (PConst b_def_1_bit1))
(define-fun let24!p () (Poly Int) (PConst b_def_2_bit1))
(define-fun let54!p () (Poly Int) (PConst b_def_1_bit2))
(define-fun let13!p () (Poly Int) (PConst b_def_2_bit2))
(define-fun let44!p () (Poly Int) (PConst b_def_1_bit3))
(define-fun let2!p () (Poly Int) (PConst b_def_2_bit3))
(define-fun let78!p () (Poly Int) (PNeg let77!p))
(define-fun let1!p () (Poly Int) (PConst 1))
(define-fun let79!p () (Poly Int) (PAdd let78!p let1!p))
(define-fun let75!p () (Poly Int) (PNeg let74!p))
(define-fun let76!p () (Poly Int) (PAdd let75!p let1!p))
(define-fun let80!p () (Poly Int) (PMul let79!p let76!p))
(define-fun let81!p () (Poly Int) (PNeg let80!p))
(define-fun let82!p () (Poly Int) (PAdd let81!p let1!p))
(define-fun let68!p () (Poly Int) (PNeg let67!p))
(define-fun let69!p () (Poly Int) (PAdd let68!p let1!p))
(define-fun let65!p () (Poly Int) (PNeg let64!p))
(define-fun let66!p () (Poly Int) (PAdd let65!p let1!p))
(define-fun let70!p () (Poly Int) (PMul let69!p let66!p))
(define-fun let71!p () (Poly Int) (PNeg let70!p))
(define-fun let72!p () (Poly Int) (PAdd let71!p let1!p))
(define-fun let23!p () (Poly Int) (PConst 2))
(define-fun let73!p () (Poly Int) (PMul let72!p let23!p))
(define-fun let58!p () (Poly Int) (PNeg let57!p))
(define-fun let59!p () (Poly Int) (PAdd let58!p let1!p))
(define-fun let55!p () (Poly Int) (PNeg let54!p))
(define-fun let56!p () (Poly Int) (PAdd let55!p let1!p))
(define-fun let60!p () (Poly Int) (PMul let59!p let56!p))
(define-fun let61!p () (Poly Int) (PNeg let60!p))
(define-fun let62!p () (Poly Int) (PAdd let61!p let1!p))
(define-fun let12!p () (Poly Int) (PConst 4))
(define-fun let63!p () (Poly Int) (PMul let62!p let12!p))
(define-fun let48!p () (Poly Int) (PNeg let47!p))
(define-fun let49!p () (Poly Int) (PAdd let48!p let1!p))
(define-fun let45!p () (Poly Int) (PNeg let44!p))
(define-fun let46!p () (Poly Int) (PAdd let45!p let1!p))
(define-fun let50!p () (Poly Int) (PMul let49!p let46!p))
(define-fun let51!p () (Poly Int) (PNeg let50!p))
(define-fun let52!p () (Poly Int) (PAdd let51!p let1!p))
(define-fun let0!p () (Poly Int) (PConst 8))
(define-fun let53!p () (Poly Int) (PMul let52!p let0!p))
(define-fun let83!p () (Poly Int) (PAdd (PAdd (PAdd let82!p let73!p) let63!p) let53!p))
(define-fun let38!p () (Poly Int) (PNeg let37!p))
(define-fun let39!p () (Poly Int) (PAdd let38!p let1!p))
(define-fun let35!p () (Poly Int) (PNeg let34!p))
(define-fun let36!p () (Poly Int) (PAdd let35!p let1!p))
(define-fun let40!p () (Poly Int) (PMul let39!p let36!p))
(define-fun let41!p () (Poly Int) (PNeg let40!p))
(define-fun let42!p () (Poly Int) (PAdd let41!p let1!p))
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
(define-fun let43!p () (Poly Int) (PAdd (PAdd (PAdd let42!p let33!p) let22!p) let11!p))
; native part
(assert (>= b_def_2_bit3 0)) ; native 0
(assert (< b_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= a_def_2_bit3 0)) ; native 2
(assert (< a_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= b_def_2_bit2 0)) ; native 4
(assert (< b_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= a_def_2_bit2 0)) ; native 6
(assert (< a_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= b_def_2_bit1 0)) ; native 8
(assert (< b_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= a_def_2_bit1 0)) ; native 10
(assert (< a_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= b_def_2_bit0 0)) ; native 12
(assert (< b_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= a_def_2_bit0 0)) ; native 14
(assert (< a_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= b_def_1_bit3 0)) ; native 16
(assert (< b_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= a_def_1_bit3 0)) ; native 18
(assert (< a_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= b_def_1_bit2 0)) ; native 20
(assert (< b_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= a_def_1_bit2 0)) ; native 22
(assert (< a_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= b_def_1_bit1 0)) ; native 24
(assert (< b_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= a_def_1_bit1 0)) ; native 26
(assert (< a_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= b_def_1_bit0 0)) ; native 28
(assert (< b_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= a_def_1_bit0 0)) ; native 30
(assert (< a_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert let93) ; native 32
(assert let92) ; native 33
(assert let91) ; native 34
(assert let90) ; native 35
(assert let88) ; native 36
(assert let87) ; native 37
(assert let86) ; native 38
(assert let85) ; native 39
(assert (not let84)) ; native 40
; algebraic part
(assert (eqmodP1 let77!p let37!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 32
(assert (eqmodP1 let67!p let27!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 33
(assert (eqmodP1 let57!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 34
(assert (eqmodP1 let47!p let5!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 35
(assert (eqmodP1 let74!p let34!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 36
(assert (eqmodP1 let64!p let24!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 37
(assert (eqmodP1 let54!p let13!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 38
(assert (eqmodP1 let44!p let2!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 39
(assert (not (eqmodP1 let83!p let43!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 40
(check-sat)
(exit)
