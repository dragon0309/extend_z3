; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvxor_4.smt2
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
(declare-fun a_def_2_bit3 () Int)
(declare-fun b_def_2_bit3 () Int)
(declare-fun a_def_2_bit2 () Int)
(declare-fun b_def_2_bit2 () Int)
(declare-fun a_def_2_bit1 () Int)
(declare-fun b_def_2_bit1 () Int)
(declare-fun a_def_2_bit0 () Int)
(declare-fun b_def_2_bit0 () Int)
(declare-fun a_def_1_bit3 () Int)
(declare-fun b_def_1_bit3 () Int)
(declare-fun a_def_1_bit2 () Int)
(declare-fun b_def_1_bit2 () Int)
(declare-fun a_def_1_bit1 () Int)
(declare-fun b_def_1_bit1 () Int)
(declare-fun a_def_1_bit0 () Int)
(declare-fun b_def_1_bit0 () Int)
(define-fun let0 () Int 8)
(define-fun let1 () Int 2)
(define-fun let2 () Int a_def_2_bit3)
(define-fun let3 () Int b_def_2_bit3)
(define-fun let4 () Int (* let3 let2 let1))
(define-fun let5 () Int (- let4))
(define-fun let6 () Int (+ let3 let2 let5))
(define-fun let7 () Int (* let6 let0))
(define-fun let8 () Int 4)
(define-fun let9 () Int a_def_2_bit2)
(define-fun let10 () Int b_def_2_bit2)
(define-fun let11 () Int (* let10 let9 let1))
(define-fun let12 () Int (- let11))
(define-fun let13 () Int (+ let10 let9 let12))
(define-fun let14 () Int (* let13 let8))
(define-fun let15 () Int a_def_2_bit1)
(define-fun let16 () Int b_def_2_bit1)
(define-fun let17 () Int (* let16 let15 let1))
(define-fun let18 () Int (- let17))
(define-fun let19 () Int (+ let16 let15 let18))
(define-fun let20 () Int (* let19 let1))
(define-fun let21 () Int a_def_2_bit0)
(define-fun let22 () Int b_def_2_bit0)
(define-fun let23 () Int (* let22 let21 let1))
(define-fun let24 () Int (- let23))
(define-fun let25 () Int (+ let22 let21 let24))
(define-fun let26 () Int (+ let25 let20 let14 let7))
(define-fun let27 () Int a_def_1_bit3)
(define-fun let28 () Int b_def_1_bit3)
(define-fun let29 () Int (* let28 let27 let1))
(define-fun let30 () Int (- let29))
(define-fun let31 () Int (+ let28 let27 let30))
(define-fun let32 () Int (* let31 let0))
(define-fun let33 () Int a_def_1_bit2)
(define-fun let34 () Int b_def_1_bit2)
(define-fun let35 () Int (* let34 let33 let1))
(define-fun let36 () Int (- let35))
(define-fun let37 () Int (+ let34 let33 let36))
(define-fun let38 () Int (* let37 let8))
(define-fun let39 () Int a_def_1_bit1)
(define-fun let40 () Int b_def_1_bit1)
(define-fun let41 () Int (* let40 let39 let1))
(define-fun let42 () Int (- let41))
(define-fun let43 () Int (+ let40 let39 let42))
(define-fun let44 () Int (* let43 let1))
(define-fun let45 () Int a_def_1_bit0)
(define-fun let46 () Int b_def_1_bit0)
(define-fun let47 () Int (* let46 let45 let1))
(define-fun let48 () Int (- let47))
(define-fun let49 () Int (+ let46 let45 let48))
(define-fun let50 () Int (+ let49 let44 let38 let32))
(define-fun let51 () Bool (= (mod (- let50 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let52 () Bool (= (mod (- let28 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let53 () Bool (= (mod (- let34 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let54 () Bool (= (mod (- let40 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let55 () Bool (= (mod (- let46 let22) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let56 () Bool (and let55 let54 let53 let52))
(define-fun let57 () Bool (= (mod (- let27 let2) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let58 () Bool (= (mod (- let33 let9) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let59 () Bool (= (mod (- let39 let15) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let60 () Bool (= (mod (- let45 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let61 () Bool (and let60 let59 let58 let57))
(define-fun let62 () Bool (and let61 let56))
(define-fun let63 () Bool (=> let62 let51))
(define-fun let64 () Bool (not let63))
(define-fun let45!p () (Poly Int) (PConst a_def_1_bit0))
(define-fun let21!p () (Poly Int) (PConst a_def_2_bit0))
(define-fun let39!p () (Poly Int) (PConst a_def_1_bit1))
(define-fun let15!p () (Poly Int) (PConst a_def_2_bit1))
(define-fun let33!p () (Poly Int) (PConst a_def_1_bit2))
(define-fun let9!p () (Poly Int) (PConst a_def_2_bit2))
(define-fun let27!p () (Poly Int) (PConst a_def_1_bit3))
(define-fun let2!p () (Poly Int) (PConst a_def_2_bit3))
(define-fun let46!p () (Poly Int) (PConst b_def_1_bit0))
(define-fun let22!p () (Poly Int) (PConst b_def_2_bit0))
(define-fun let40!p () (Poly Int) (PConst b_def_1_bit1))
(define-fun let16!p () (Poly Int) (PConst b_def_2_bit1))
(define-fun let34!p () (Poly Int) (PConst b_def_1_bit2))
(define-fun let10!p () (Poly Int) (PConst b_def_2_bit2))
(define-fun let28!p () (Poly Int) (PConst b_def_1_bit3))
(define-fun let3!p () (Poly Int) (PConst b_def_2_bit3))
(define-fun let1!p () (Poly Int) (PConst 2))
(define-fun let47!p () (Poly Int) (PMul (PMul let46!p let45!p) let1!p))
(define-fun let48!p () (Poly Int) (PNeg let47!p))
(define-fun let49!p () (Poly Int) (PAdd (PAdd let46!p let45!p) let48!p))
(define-fun let41!p () (Poly Int) (PMul (PMul let40!p let39!p) let1!p))
(define-fun let42!p () (Poly Int) (PNeg let41!p))
(define-fun let43!p () (Poly Int) (PAdd (PAdd let40!p let39!p) let42!p))
(define-fun let44!p () (Poly Int) (PMul let43!p let1!p))
(define-fun let35!p () (Poly Int) (PMul (PMul let34!p let33!p) let1!p))
(define-fun let36!p () (Poly Int) (PNeg let35!p))
(define-fun let37!p () (Poly Int) (PAdd (PAdd let34!p let33!p) let36!p))
(define-fun let8!p () (Poly Int) (PConst 4))
(define-fun let38!p () (Poly Int) (PMul let37!p let8!p))
(define-fun let29!p () (Poly Int) (PMul (PMul let28!p let27!p) let1!p))
(define-fun let30!p () (Poly Int) (PNeg let29!p))
(define-fun let31!p () (Poly Int) (PAdd (PAdd let28!p let27!p) let30!p))
(define-fun let0!p () (Poly Int) (PConst 8))
(define-fun let32!p () (Poly Int) (PMul let31!p let0!p))
(define-fun let50!p () (Poly Int) (PAdd (PAdd (PAdd let49!p let44!p) let38!p) let32!p))
(define-fun let23!p () (Poly Int) (PMul (PMul let22!p let21!p) let1!p))
(define-fun let24!p () (Poly Int) (PNeg let23!p))
(define-fun let25!p () (Poly Int) (PAdd (PAdd let22!p let21!p) let24!p))
(define-fun let17!p () (Poly Int) (PMul (PMul let16!p let15!p) let1!p))
(define-fun let18!p () (Poly Int) (PNeg let17!p))
(define-fun let19!p () (Poly Int) (PAdd (PAdd let16!p let15!p) let18!p))
(define-fun let20!p () (Poly Int) (PMul let19!p let1!p))
(define-fun let11!p () (Poly Int) (PMul (PMul let10!p let9!p) let1!p))
(define-fun let12!p () (Poly Int) (PNeg let11!p))
(define-fun let13!p () (Poly Int) (PAdd (PAdd let10!p let9!p) let12!p))
(define-fun let14!p () (Poly Int) (PMul let13!p let8!p))
(define-fun let4!p () (Poly Int) (PMul (PMul let3!p let2!p) let1!p))
(define-fun let5!p () (Poly Int) (PNeg let4!p))
(define-fun let6!p () (Poly Int) (PAdd (PAdd let3!p let2!p) let5!p))
(define-fun let7!p () (Poly Int) (PMul let6!p let0!p))
(define-fun let26!p () (Poly Int) (PAdd (PAdd (PAdd let25!p let20!p) let14!p) let7!p))
; native part
(assert (>= a_def_2_bit3 0)) ; native 0
(assert (< a_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= b_def_2_bit3 0)) ; native 2
(assert (< b_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= a_def_2_bit2 0)) ; native 4
(assert (< a_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= b_def_2_bit2 0)) ; native 6
(assert (< b_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= a_def_2_bit1 0)) ; native 8
(assert (< a_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= b_def_2_bit1 0)) ; native 10
(assert (< b_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= a_def_2_bit0 0)) ; native 12
(assert (< a_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= b_def_2_bit0 0)) ; native 14
(assert (< b_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= a_def_1_bit3 0)) ; native 16
(assert (< a_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= b_def_1_bit3 0)) ; native 18
(assert (< b_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= a_def_1_bit2 0)) ; native 20
(assert (< a_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= b_def_1_bit2 0)) ; native 22
(assert (< b_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= a_def_1_bit1 0)) ; native 24
(assert (< a_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= b_def_1_bit1 0)) ; native 26
(assert (< b_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= a_def_1_bit0 0)) ; native 28
(assert (< a_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= b_def_1_bit0 0)) ; native 30
(assert (< b_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert let60) ; native 32
(assert let59) ; native 33
(assert let58) ; native 34
(assert let57) ; native 35
(assert let55) ; native 36
(assert let54) ; native 37
(assert let53) ; native 38
(assert let52) ; native 39
(assert (not let51)) ; native 40
; algebraic part
(assert (eqmodP1 let45!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 32
(assert (eqmodP1 let39!p let15!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 33
(assert (eqmodP1 let33!p let9!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 34
(assert (eqmodP1 let27!p let2!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 35
(assert (eqmodP1 let46!p let22!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 36
(assert (eqmodP1 let40!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 37
(assert (eqmodP1 let34!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 38
(assert (eqmodP1 let28!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 39
(assert (not (eqmodP1 let50!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 40
(check-sat)
(exit)
