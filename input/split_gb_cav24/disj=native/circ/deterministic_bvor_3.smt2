; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvor_3.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 6/6/6/6 disj 0/0/0/0 neg 1/1/1/1 other 24/0/24/0; selectors 0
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
(declare-fun b_def_2_bit2 () Int)
(declare-fun a_def_2_bit2 () Int)
(declare-fun b_def_2_bit1 () Int)
(declare-fun a_def_2_bit1 () Int)
(declare-fun b_def_2_bit0 () Int)
(declare-fun a_def_2_bit0 () Int)
(declare-fun b_def_1_bit2 () Int)
(declare-fun a_def_1_bit2 () Int)
(declare-fun b_def_1_bit1 () Int)
(declare-fun a_def_1_bit1 () Int)
(declare-fun b_def_1_bit0 () Int)
(declare-fun a_def_1_bit0 () Int)
(define-fun let0 () Int 4)
(define-fun let1 () Int 1)
(define-fun let2 () Int b_def_2_bit2)
(define-fun let3 () Int (- let2))
(define-fun let4 () Int (+ let3 let1))
(define-fun let5 () Int a_def_2_bit2)
(define-fun let6 () Int (- let5))
(define-fun let7 () Int (+ let6 let1))
(define-fun let8 () Int (* let7 let4))
(define-fun let9 () Int (- let8))
(define-fun let10 () Int (+ let9 let1))
(define-fun let11 () Int (* let10 let0))
(define-fun let12 () Int 2)
(define-fun let13 () Int b_def_2_bit1)
(define-fun let14 () Int (- let13))
(define-fun let15 () Int (+ let14 let1))
(define-fun let16 () Int a_def_2_bit1)
(define-fun let17 () Int (- let16))
(define-fun let18 () Int (+ let17 let1))
(define-fun let19 () Int (* let18 let15))
(define-fun let20 () Int (- let19))
(define-fun let21 () Int (+ let20 let1))
(define-fun let22 () Int (* let21 let12))
(define-fun let23 () Int b_def_2_bit0)
(define-fun let24 () Int (- let23))
(define-fun let25 () Int (+ let24 let1))
(define-fun let26 () Int a_def_2_bit0)
(define-fun let27 () Int (- let26))
(define-fun let28 () Int (+ let27 let1))
(define-fun let29 () Int (* let28 let25))
(define-fun let30 () Int (- let29))
(define-fun let31 () Int (+ let30 let1))
(define-fun let32 () Int (+ let31 let22 let11))
(define-fun let33 () Int b_def_1_bit2)
(define-fun let34 () Int (- let33))
(define-fun let35 () Int (+ let34 let1))
(define-fun let36 () Int a_def_1_bit2)
(define-fun let37 () Int (- let36))
(define-fun let38 () Int (+ let37 let1))
(define-fun let39 () Int (* let38 let35))
(define-fun let40 () Int (- let39))
(define-fun let41 () Int (+ let40 let1))
(define-fun let42 () Int (* let41 let0))
(define-fun let43 () Int b_def_1_bit1)
(define-fun let44 () Int (- let43))
(define-fun let45 () Int (+ let44 let1))
(define-fun let46 () Int a_def_1_bit1)
(define-fun let47 () Int (- let46))
(define-fun let48 () Int (+ let47 let1))
(define-fun let49 () Int (* let48 let45))
(define-fun let50 () Int (- let49))
(define-fun let51 () Int (+ let50 let1))
(define-fun let52 () Int (* let51 let12))
(define-fun let53 () Int b_def_1_bit0)
(define-fun let54 () Int (- let53))
(define-fun let55 () Int (+ let54 let1))
(define-fun let56 () Int a_def_1_bit0)
(define-fun let57 () Int (- let56))
(define-fun let58 () Int (+ let57 let1))
(define-fun let59 () Int (* let58 let55))
(define-fun let60 () Int (- let59))
(define-fun let61 () Int (+ let60 let1))
(define-fun let62 () Int (+ let61 let52 let42))
(define-fun let63 () Bool (= (mod (- let62 let32) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let64 () Bool (= (mod (- let33 let2) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let65 () Bool (= (mod (- let43 let13) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let66 () Bool (= (mod (- let53 let23) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let67 () Bool (and let66 let65 let64))
(define-fun let68 () Bool (= (mod (- let36 let5) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let69 () Bool (= (mod (- let46 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let70 () Bool (= (mod (- let56 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let71 () Bool (and let70 let69 let68))
(define-fun let72 () Bool (and let71 let67))
(define-fun let73 () Bool (=> let72 let63))
(define-fun let74 () Bool (not let73))
(define-fun let56!p () (Poly Int) (PConst a_def_1_bit0))
(define-fun let26!p () (Poly Int) (PConst a_def_2_bit0))
(define-fun let46!p () (Poly Int) (PConst a_def_1_bit1))
(define-fun let16!p () (Poly Int) (PConst a_def_2_bit1))
(define-fun let36!p () (Poly Int) (PConst a_def_1_bit2))
(define-fun let5!p () (Poly Int) (PConst a_def_2_bit2))
(define-fun let53!p () (Poly Int) (PConst b_def_1_bit0))
(define-fun let23!p () (Poly Int) (PConst b_def_2_bit0))
(define-fun let43!p () (Poly Int) (PConst b_def_1_bit1))
(define-fun let13!p () (Poly Int) (PConst b_def_2_bit1))
(define-fun let33!p () (Poly Int) (PConst b_def_1_bit2))
(define-fun let2!p () (Poly Int) (PConst b_def_2_bit2))
(define-fun let57!p () (Poly Int) (PNeg let56!p))
(define-fun let1!p () (Poly Int) (PConst 1))
(define-fun let58!p () (Poly Int) (PAdd let57!p let1!p))
(define-fun let54!p () (Poly Int) (PNeg let53!p))
(define-fun let55!p () (Poly Int) (PAdd let54!p let1!p))
(define-fun let59!p () (Poly Int) (PMul let58!p let55!p))
(define-fun let60!p () (Poly Int) (PNeg let59!p))
(define-fun let61!p () (Poly Int) (PAdd let60!p let1!p))
(define-fun let47!p () (Poly Int) (PNeg let46!p))
(define-fun let48!p () (Poly Int) (PAdd let47!p let1!p))
(define-fun let44!p () (Poly Int) (PNeg let43!p))
(define-fun let45!p () (Poly Int) (PAdd let44!p let1!p))
(define-fun let49!p () (Poly Int) (PMul let48!p let45!p))
(define-fun let50!p () (Poly Int) (PNeg let49!p))
(define-fun let51!p () (Poly Int) (PAdd let50!p let1!p))
(define-fun let12!p () (Poly Int) (PConst 2))
(define-fun let52!p () (Poly Int) (PMul let51!p let12!p))
(define-fun let37!p () (Poly Int) (PNeg let36!p))
(define-fun let38!p () (Poly Int) (PAdd let37!p let1!p))
(define-fun let34!p () (Poly Int) (PNeg let33!p))
(define-fun let35!p () (Poly Int) (PAdd let34!p let1!p))
(define-fun let39!p () (Poly Int) (PMul let38!p let35!p))
(define-fun let40!p () (Poly Int) (PNeg let39!p))
(define-fun let41!p () (Poly Int) (PAdd let40!p let1!p))
(define-fun let0!p () (Poly Int) (PConst 4))
(define-fun let42!p () (Poly Int) (PMul let41!p let0!p))
(define-fun let62!p () (Poly Int) (PAdd (PAdd let61!p let52!p) let42!p))
(define-fun let27!p () (Poly Int) (PNeg let26!p))
(define-fun let28!p () (Poly Int) (PAdd let27!p let1!p))
(define-fun let24!p () (Poly Int) (PNeg let23!p))
(define-fun let25!p () (Poly Int) (PAdd let24!p let1!p))
(define-fun let29!p () (Poly Int) (PMul let28!p let25!p))
(define-fun let30!p () (Poly Int) (PNeg let29!p))
(define-fun let31!p () (Poly Int) (PAdd let30!p let1!p))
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
(define-fun let32!p () (Poly Int) (PAdd (PAdd let31!p let22!p) let11!p))
; native part
(assert (>= b_def_2_bit2 0)) ; native 0
(assert (< b_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= a_def_2_bit2 0)) ; native 2
(assert (< a_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= b_def_2_bit1 0)) ; native 4
(assert (< b_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= a_def_2_bit1 0)) ; native 6
(assert (< a_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= b_def_2_bit0 0)) ; native 8
(assert (< b_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= a_def_2_bit0 0)) ; native 10
(assert (< a_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= b_def_1_bit2 0)) ; native 12
(assert (< b_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= a_def_1_bit2 0)) ; native 14
(assert (< a_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= b_def_1_bit1 0)) ; native 16
(assert (< b_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= a_def_1_bit1 0)) ; native 18
(assert (< a_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= b_def_1_bit0 0)) ; native 20
(assert (< b_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= a_def_1_bit0 0)) ; native 22
(assert (< a_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert let70) ; native 24
(assert let69) ; native 25
(assert let68) ; native 26
(assert let66) ; native 27
(assert let65) ; native 28
(assert let64) ; native 29
(assert (not let63)) ; native 30
; algebraic part
(assert (eqmodP1 let56!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 24
(assert (eqmodP1 let46!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 25
(assert (eqmodP1 let36!p let5!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 26
(assert (eqmodP1 let53!p let23!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 27
(assert (eqmodP1 let43!p let13!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 28
(assert (eqmodP1 let33!p let2!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 29
(assert (not (eqmodP1 let62!p let32!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 30
(check-sat)
(exit)
