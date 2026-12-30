; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvlshr_2.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 12/12/12/12 disj 0/0/0/0 neg 1/1/1/1 other 28/0/28/0; selectors 0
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
(declare-fun fresh_pf3_shift_bit0 () Int)
(declare-fun fresh_pf4_shift_bit1 () Int)
(declare-fun fresh_pf0_shift_bit0 () Int)
(declare-fun fresh_pf1_shift_bit1 () Int)
(declare-fun b_def_2_bit1 () Int)
(declare-fun b_def_1_bit1 () Int)
(declare-fun b_def_2_bit0 () Int)
(declare-fun b_def_1_bit0 () Int)
(declare-fun a_def_2_bit1 () Int)
(declare-fun a_def_1_bit1 () Int)
(declare-fun a_def_2_bit0 () Int)
(declare-fun a_def_1_bit0 () Int)
(declare-fun fresh_pf5_shift_bit2 () Int)
(declare-fun fresh_pf2_shift_bit2 () Int)
(define-fun let0 () Int 2)
(define-fun let1 () Int fresh_pf3_shift_bit0)
(define-fun let2 () Int (* let1 let0))
(define-fun let3 () Int fresh_pf4_shift_bit1)
(define-fun let4 () Int (+ let3 let2))
(define-fun let5 () Int fresh_pf0_shift_bit0)
(define-fun let6 () Int (* let5 let0))
(define-fun let7 () Int fresh_pf1_shift_bit1)
(define-fun let8 () Int (+ let7 let6))
(define-fun let9 () Bool (= (mod (- let8 let4) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let10 () Int b_def_2_bit1)
(define-fun let11 () Int b_def_1_bit1)
(define-fun let12 () Bool (= (mod (- let11 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let13 () Int b_def_2_bit0)
(define-fun let14 () Int b_def_1_bit0)
(define-fun let15 () Bool (= (mod (- let14 let13) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Bool (and let15 let12))
(define-fun let17 () Int a_def_2_bit1)
(define-fun let18 () Int a_def_1_bit1)
(define-fun let19 () Bool (= (mod (- let18 let17) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let20 () Int a_def_2_bit0)
(define-fun let21 () Int a_def_1_bit0)
(define-fun let22 () Bool (= (mod (- let21 let20) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let23 () Bool (and let22 let19))
(define-fun let24 () Bool (and let23 let16))
(define-fun let25 () Int (* let20 let0))
(define-fun let26 () Int (+ let17 let25))
(define-fun let27 () Int (- let26))
(define-fun let28 () Int (* let26 let0))
(define-fun let29 () Int (+ let28 let27))
(define-fun let30 () Int (* let13 let29))
(define-fun let31 () Int (+ let30 let26))
(define-fun let32 () Int (- let31))
(define-fun let33 () Int (* let10 let32))
(define-fun let34 () Int (+ let33 let31))
(define-fun let35 () Int 4)
(define-fun let36 () Int fresh_pf5_shift_bit2)
(define-fun let37 () Int (* let36 let35))
(define-fun let38 () Int (* let3 let0))
(define-fun let39 () Int (+ let1 let38 let37))
(define-fun let40 () Bool (= (mod (- let39 let34) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Int (* let36 let36))
(define-fun let42 () Bool (= (mod (- let41 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let43 () Int (* let3 let3))
(define-fun let44 () Bool (= (mod (- let43 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let45 () Int (* let1 let1))
(define-fun let46 () Bool (= (mod (- let45 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let47 () Bool (and let46 let44 let42 let40))
(define-fun let48 () Int (* let21 let0))
(define-fun let49 () Int (+ let18 let48))
(define-fun let50 () Int (- let49))
(define-fun let51 () Int (* let49 let0))
(define-fun let52 () Int (+ let51 let50))
(define-fun let53 () Int (* let14 let52))
(define-fun let54 () Int (+ let53 let49))
(define-fun let55 () Int (- let54))
(define-fun let56 () Int (* let11 let55))
(define-fun let57 () Int (+ let56 let54))
(define-fun let58 () Int fresh_pf2_shift_bit2)
(define-fun let59 () Int (* let58 let35))
(define-fun let60 () Int (* let7 let0))
(define-fun let61 () Int (+ let5 let60 let59))
(define-fun let62 () Bool (= (mod (- let61 let57) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let63 () Int (* let58 let58))
(define-fun let64 () Bool (= (mod (- let63 let58) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let65 () Int (* let7 let7))
(define-fun let66 () Bool (= (mod (- let65 let7) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let67 () Int (* let5 let5))
(define-fun let68 () Bool (= (mod (- let67 let5) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let69 () Bool (and let68 let66 let64 let62))
(define-fun let70 () Bool (and let69 let47 let24))
(define-fun let71 () Bool (=> let70 let9))
(define-fun let72 () Bool (not let71))
(define-fun let5!p () (Poly Int) (PConst fresh_pf0_shift_bit0))
(define-fun let67!p () (Poly Int) (PMul let5!p let5!p))
(define-fun let7!p () (Poly Int) (PConst fresh_pf1_shift_bit1))
(define-fun let65!p () (Poly Int) (PMul let7!p let7!p))
(define-fun let58!p () (Poly Int) (PConst fresh_pf2_shift_bit2))
(define-fun let63!p () (Poly Int) (PMul let58!p let58!p))
(define-fun let0!p () (Poly Int) (PConst 2))
(define-fun let60!p () (Poly Int) (PMul let7!p let0!p))
(define-fun let35!p () (Poly Int) (PConst 4))
(define-fun let59!p () (Poly Int) (PMul let58!p let35!p))
(define-fun let61!p () (Poly Int) (PAdd (PAdd let5!p let60!p) let59!p))
(define-fun let11!p () (Poly Int) (PConst b_def_1_bit1))
(define-fun let14!p () (Poly Int) (PConst b_def_1_bit0))
(define-fun let18!p () (Poly Int) (PConst a_def_1_bit1))
(define-fun let21!p () (Poly Int) (PConst a_def_1_bit0))
(define-fun let48!p () (Poly Int) (PMul let21!p let0!p))
(define-fun let49!p () (Poly Int) (PAdd let18!p let48!p))
(define-fun let51!p () (Poly Int) (PMul let49!p let0!p))
(define-fun let50!p () (Poly Int) (PNeg let49!p))
(define-fun let52!p () (Poly Int) (PAdd let51!p let50!p))
(define-fun let53!p () (Poly Int) (PMul let14!p let52!p))
(define-fun let54!p () (Poly Int) (PAdd let53!p let49!p))
(define-fun let55!p () (Poly Int) (PNeg let54!p))
(define-fun let56!p () (Poly Int) (PMul let11!p let55!p))
(define-fun let57!p () (Poly Int) (PAdd let56!p let54!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf3_shift_bit0))
(define-fun let45!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let3!p () (Poly Int) (PConst fresh_pf4_shift_bit1))
(define-fun let43!p () (Poly Int) (PMul let3!p let3!p))
(define-fun let36!p () (Poly Int) (PConst fresh_pf5_shift_bit2))
(define-fun let41!p () (Poly Int) (PMul let36!p let36!p))
(define-fun let38!p () (Poly Int) (PMul let3!p let0!p))
(define-fun let37!p () (Poly Int) (PMul let36!p let35!p))
(define-fun let39!p () (Poly Int) (PAdd (PAdd let1!p let38!p) let37!p))
(define-fun let10!p () (Poly Int) (PConst b_def_2_bit1))
(define-fun let13!p () (Poly Int) (PConst b_def_2_bit0))
(define-fun let17!p () (Poly Int) (PConst a_def_2_bit1))
(define-fun let20!p () (Poly Int) (PConst a_def_2_bit0))
(define-fun let25!p () (Poly Int) (PMul let20!p let0!p))
(define-fun let26!p () (Poly Int) (PAdd let17!p let25!p))
(define-fun let28!p () (Poly Int) (PMul let26!p let0!p))
(define-fun let27!p () (Poly Int) (PNeg let26!p))
(define-fun let29!p () (Poly Int) (PAdd let28!p let27!p))
(define-fun let30!p () (Poly Int) (PMul let13!p let29!p))
(define-fun let31!p () (Poly Int) (PAdd let30!p let26!p))
(define-fun let32!p () (Poly Int) (PNeg let31!p))
(define-fun let33!p () (Poly Int) (PMul let10!p let32!p))
(define-fun let34!p () (Poly Int) (PAdd let33!p let31!p))
(define-fun let6!p () (Poly Int) (PMul let5!p let0!p))
(define-fun let8!p () (Poly Int) (PAdd let7!p let6!p))
(define-fun let2!p () (Poly Int) (PMul let1!p let0!p))
(define-fun let4!p () (Poly Int) (PAdd let3!p let2!p))
; native part
(assert (>= fresh_pf3_shift_bit0 0)) ; native 0
(assert (< fresh_pf3_shift_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf4_shift_bit1 0)) ; native 2
(assert (< fresh_pf4_shift_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf0_shift_bit0 0)) ; native 4
(assert (< fresh_pf0_shift_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf1_shift_bit1 0)) ; native 6
(assert (< fresh_pf1_shift_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= b_def_2_bit1 0)) ; native 8
(assert (< b_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= b_def_1_bit1 0)) ; native 10
(assert (< b_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= b_def_2_bit0 0)) ; native 12
(assert (< b_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= b_def_1_bit0 0)) ; native 14
(assert (< b_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= a_def_2_bit1 0)) ; native 16
(assert (< a_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= a_def_1_bit1 0)) ; native 18
(assert (< a_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= a_def_2_bit0 0)) ; native 20
(assert (< a_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= a_def_1_bit0 0)) ; native 22
(assert (< a_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf5_shift_bit2 0)) ; native 24
(assert (< fresh_pf5_shift_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf2_shift_bit2 0)) ; native 26
(assert (< fresh_pf2_shift_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert let68) ; native 28
(assert let66) ; native 29
(assert let64) ; native 30
(assert let62) ; native 31
(assert let46) ; native 32
(assert let44) ; native 33
(assert let42) ; native 34
(assert let40) ; native 35
(assert let22) ; native 36
(assert let19) ; native 37
(assert let15) ; native 38
(assert let12) ; native 39
(assert (not let9)) ; native 40
; algebraic part
(assert (eqmodP1 let67!p let5!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 28
(assert (eqmodP1 let65!p let7!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 29
(assert (eqmodP1 let63!p let58!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 30
(assert (eqmodP1 let61!p let57!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 31
(assert (eqmodP1 let45!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 32
(assert (eqmodP1 let43!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 33
(assert (eqmodP1 let41!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 34
(assert (eqmodP1 let39!p let34!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 35
(assert (eqmodP1 let21!p let20!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 36
(assert (eqmodP1 let18!p let17!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 37
(assert (eqmodP1 let14!p let13!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 38
(assert (eqmodP1 let11!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 39
(assert (not (eqmodP1 let8!p let4!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 40
(check-sat)
(exit)
