; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvxor_5.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 10/10/10/10 disj 0/0/0/0 neg 1/1/1/1 other 40/0/40/0; selectors 0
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
(define-fun let0 () Int 16)
(define-fun let1 () Int 2)
(define-fun let2 () Int a_def_2_bit4)
(define-fun let3 () Int b_def_2_bit4)
(define-fun let4 () Int (* let3 let2 let1))
(define-fun let5 () Int (- let4))
(define-fun let6 () Int (+ let3 let2 let5))
(define-fun let7 () Int (* let6 let0))
(define-fun let8 () Int 8)
(define-fun let9 () Int a_def_2_bit3)
(define-fun let10 () Int b_def_2_bit3)
(define-fun let11 () Int (* let10 let9 let1))
(define-fun let12 () Int (- let11))
(define-fun let13 () Int (+ let10 let9 let12))
(define-fun let14 () Int (* let13 let8))
(define-fun let15 () Int 4)
(define-fun let16 () Int a_def_2_bit2)
(define-fun let17 () Int b_def_2_bit2)
(define-fun let18 () Int (* let17 let16 let1))
(define-fun let19 () Int (- let18))
(define-fun let20 () Int (+ let17 let16 let19))
(define-fun let21 () Int (* let20 let15))
(define-fun let22 () Int a_def_2_bit1)
(define-fun let23 () Int b_def_2_bit1)
(define-fun let24 () Int (* let23 let22 let1))
(define-fun let25 () Int (- let24))
(define-fun let26 () Int (+ let23 let22 let25))
(define-fun let27 () Int (* let26 let1))
(define-fun let28 () Int a_def_2_bit0)
(define-fun let29 () Int b_def_2_bit0)
(define-fun let30 () Int (* let29 let28 let1))
(define-fun let31 () Int (- let30))
(define-fun let32 () Int (+ let29 let28 let31))
(define-fun let33 () Int (+ let32 let27 let21 let14 let7))
(define-fun let34 () Int a_def_1_bit4)
(define-fun let35 () Int b_def_1_bit4)
(define-fun let36 () Int (* let35 let34 let1))
(define-fun let37 () Int (- let36))
(define-fun let38 () Int (+ let35 let34 let37))
(define-fun let39 () Int (* let38 let0))
(define-fun let40 () Int a_def_1_bit3)
(define-fun let41 () Int b_def_1_bit3)
(define-fun let42 () Int (* let41 let40 let1))
(define-fun let43 () Int (- let42))
(define-fun let44 () Int (+ let41 let40 let43))
(define-fun let45 () Int (* let44 let8))
(define-fun let46 () Int a_def_1_bit2)
(define-fun let47 () Int b_def_1_bit2)
(define-fun let48 () Int (* let47 let46 let1))
(define-fun let49 () Int (- let48))
(define-fun let50 () Int (+ let47 let46 let49))
(define-fun let51 () Int (* let50 let15))
(define-fun let52 () Int a_def_1_bit1)
(define-fun let53 () Int b_def_1_bit1)
(define-fun let54 () Int (* let53 let52 let1))
(define-fun let55 () Int (- let54))
(define-fun let56 () Int (+ let53 let52 let55))
(define-fun let57 () Int (* let56 let1))
(define-fun let58 () Int a_def_1_bit0)
(define-fun let59 () Int b_def_1_bit0)
(define-fun let60 () Int (* let59 let58 let1))
(define-fun let61 () Int (- let60))
(define-fun let62 () Int (+ let59 let58 let61))
(define-fun let63 () Int (+ let62 let57 let51 let45 let39))
(define-fun let64 () Bool (= (mod (- let63 let33) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let65 () Bool (= (mod (- let35 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let66 () Bool (= (mod (- let41 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let67 () Bool (= (mod (- let47 let17) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let68 () Bool (= (mod (- let53 let23) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let69 () Bool (= (mod (- let59 let29) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let70 () Bool (and let69 let68 let67 let66 let65))
(define-fun let71 () Bool (= (mod (- let34 let2) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let72 () Bool (= (mod (- let40 let9) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let73 () Bool (= (mod (- let46 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let74 () Bool (= (mod (- let52 let22) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let75 () Bool (= (mod (- let58 let28) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let76 () Bool (and let75 let74 let73 let72 let71))
(define-fun let77 () Bool (and let76 let70))
(define-fun let78 () Bool (=> let77 let64))
(define-fun let79 () Bool (not let78))
(define-fun let58!p () (Poly Int) (PConst a_def_1_bit0))
(define-fun let28!p () (Poly Int) (PConst a_def_2_bit0))
(define-fun let52!p () (Poly Int) (PConst a_def_1_bit1))
(define-fun let22!p () (Poly Int) (PConst a_def_2_bit1))
(define-fun let46!p () (Poly Int) (PConst a_def_1_bit2))
(define-fun let16!p () (Poly Int) (PConst a_def_2_bit2))
(define-fun let40!p () (Poly Int) (PConst a_def_1_bit3))
(define-fun let9!p () (Poly Int) (PConst a_def_2_bit3))
(define-fun let34!p () (Poly Int) (PConst a_def_1_bit4))
(define-fun let2!p () (Poly Int) (PConst a_def_2_bit4))
(define-fun let59!p () (Poly Int) (PConst b_def_1_bit0))
(define-fun let29!p () (Poly Int) (PConst b_def_2_bit0))
(define-fun let53!p () (Poly Int) (PConst b_def_1_bit1))
(define-fun let23!p () (Poly Int) (PConst b_def_2_bit1))
(define-fun let47!p () (Poly Int) (PConst b_def_1_bit2))
(define-fun let17!p () (Poly Int) (PConst b_def_2_bit2))
(define-fun let41!p () (Poly Int) (PConst b_def_1_bit3))
(define-fun let10!p () (Poly Int) (PConst b_def_2_bit3))
(define-fun let35!p () (Poly Int) (PConst b_def_1_bit4))
(define-fun let3!p () (Poly Int) (PConst b_def_2_bit4))
(define-fun let1!p () (Poly Int) (PConst 2))
(define-fun let60!p () (Poly Int) (PMul (PMul let59!p let58!p) let1!p))
(define-fun let61!p () (Poly Int) (PNeg let60!p))
(define-fun let62!p () (Poly Int) (PAdd (PAdd let59!p let58!p) let61!p))
(define-fun let54!p () (Poly Int) (PMul (PMul let53!p let52!p) let1!p))
(define-fun let55!p () (Poly Int) (PNeg let54!p))
(define-fun let56!p () (Poly Int) (PAdd (PAdd let53!p let52!p) let55!p))
(define-fun let57!p () (Poly Int) (PMul let56!p let1!p))
(define-fun let48!p () (Poly Int) (PMul (PMul let47!p let46!p) let1!p))
(define-fun let49!p () (Poly Int) (PNeg let48!p))
(define-fun let50!p () (Poly Int) (PAdd (PAdd let47!p let46!p) let49!p))
(define-fun let15!p () (Poly Int) (PConst 4))
(define-fun let51!p () (Poly Int) (PMul let50!p let15!p))
(define-fun let42!p () (Poly Int) (PMul (PMul let41!p let40!p) let1!p))
(define-fun let43!p () (Poly Int) (PNeg let42!p))
(define-fun let44!p () (Poly Int) (PAdd (PAdd let41!p let40!p) let43!p))
(define-fun let8!p () (Poly Int) (PConst 8))
(define-fun let45!p () (Poly Int) (PMul let44!p let8!p))
(define-fun let36!p () (Poly Int) (PMul (PMul let35!p let34!p) let1!p))
(define-fun let37!p () (Poly Int) (PNeg let36!p))
(define-fun let38!p () (Poly Int) (PAdd (PAdd let35!p let34!p) let37!p))
(define-fun let0!p () (Poly Int) (PConst 16))
(define-fun let39!p () (Poly Int) (PMul let38!p let0!p))
(define-fun let63!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let62!p let57!p) let51!p) let45!p) let39!p))
(define-fun let30!p () (Poly Int) (PMul (PMul let29!p let28!p) let1!p))
(define-fun let31!p () (Poly Int) (PNeg let30!p))
(define-fun let32!p () (Poly Int) (PAdd (PAdd let29!p let28!p) let31!p))
(define-fun let24!p () (Poly Int) (PMul (PMul let23!p let22!p) let1!p))
(define-fun let25!p () (Poly Int) (PNeg let24!p))
(define-fun let26!p () (Poly Int) (PAdd (PAdd let23!p let22!p) let25!p))
(define-fun let27!p () (Poly Int) (PMul let26!p let1!p))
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
(define-fun let33!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let32!p let27!p) let21!p) let14!p) let7!p))
; native part
(assert (>= a_def_2_bit4 0)) ; native 0
(assert (< a_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= b_def_2_bit4 0)) ; native 2
(assert (< b_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= a_def_2_bit3 0)) ; native 4
(assert (< a_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= b_def_2_bit3 0)) ; native 6
(assert (< b_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= a_def_2_bit2 0)) ; native 8
(assert (< a_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= b_def_2_bit2 0)) ; native 10
(assert (< b_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= a_def_2_bit1 0)) ; native 12
(assert (< a_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= b_def_2_bit1 0)) ; native 14
(assert (< b_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= a_def_2_bit0 0)) ; native 16
(assert (< a_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= b_def_2_bit0 0)) ; native 18
(assert (< b_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= a_def_1_bit4 0)) ; native 20
(assert (< a_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= b_def_1_bit4 0)) ; native 22
(assert (< b_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= a_def_1_bit3 0)) ; native 24
(assert (< a_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= b_def_1_bit3 0)) ; native 26
(assert (< b_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= a_def_1_bit2 0)) ; native 28
(assert (< a_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= b_def_1_bit2 0)) ; native 30
(assert (< b_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= a_def_1_bit1 0)) ; native 32
(assert (< a_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= b_def_1_bit1 0)) ; native 34
(assert (< b_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= a_def_1_bit0 0)) ; native 36
(assert (< a_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= b_def_1_bit0 0)) ; native 38
(assert (< b_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert let75) ; native 40
(assert let74) ; native 41
(assert let73) ; native 42
(assert let72) ; native 43
(assert let71) ; native 44
(assert let69) ; native 45
(assert let68) ; native 46
(assert let67) ; native 47
(assert let66) ; native 48
(assert let65) ; native 49
(assert (not let64)) ; native 50
; algebraic part
(assert (eqmodP1 let58!p let28!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 40
(assert (eqmodP1 let52!p let22!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 41
(assert (eqmodP1 let46!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 42
(assert (eqmodP1 let40!p let9!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 43
(assert (eqmodP1 let34!p let2!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 44
(assert (eqmodP1 let59!p let29!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 45
(assert (eqmodP1 let53!p let23!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 46
(assert (eqmodP1 let47!p let17!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 47
(assert (eqmodP1 let41!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 48
(assert (eqmodP1 let35!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 49
(assert (not (eqmodP1 let63!p let33!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 50
(check-sat)
(exit)
