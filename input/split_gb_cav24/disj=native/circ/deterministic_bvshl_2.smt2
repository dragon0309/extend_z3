; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvshl_2.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 11/11/11/11 disj 0/0/0/0 neg 1/1/1/1 other 24/0/24/0; selectors 0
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
(declare-fun fresh_pf4_shift_bit1 () Int)
(declare-fun fresh_pf3_shift_bit0 () Int)
(declare-fun fresh_pf1_shift_bit1 () Int)
(declare-fun fresh_pf0_shift_bit0 () Int)
(declare-fun b_def_2_bit1 () Int)
(declare-fun b_def_1_bit1 () Int)
(declare-fun b_def_2_bit0 () Int)
(declare-fun b_def_1_bit0 () Int)
(declare-fun a_def_2_uint () Int)
(declare-fun a_def_1_uint () Int)
(declare-fun fresh_pf5_shift_bit2 () Int)
(declare-fun fresh_pf2_shift_bit2 () Int)
(define-fun let0 () Int 2)
(define-fun let1 () Int fresh_pf4_shift_bit1)
(define-fun let2 () Int (* let1 let0))
(define-fun let3 () Int fresh_pf3_shift_bit0)
(define-fun let4 () Int (+ let3 let2))
(define-fun let5 () Int fresh_pf1_shift_bit1)
(define-fun let6 () Int (* let5 let0))
(define-fun let7 () Int fresh_pf0_shift_bit0)
(define-fun let8 () Int (+ let7 let6))
(define-fun let9 () Bool (= (mod (- let8 let4) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let10 () Int b_def_2_bit1)
(define-fun let11 () Int b_def_1_bit1)
(define-fun let12 () Bool (= (mod (- let11 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let13 () Int b_def_2_bit0)
(define-fun let14 () Int b_def_1_bit0)
(define-fun let15 () Bool (= (mod (- let14 let13) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Bool (and let15 let12))
(define-fun let17 () Int a_def_2_uint)
(define-fun let18 () Int a_def_1_uint)
(define-fun let19 () Bool (= (mod (- let18 let17) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let20 () Bool (and let19 let16))
(define-fun let21 () Int (- let17))
(define-fun let22 () Int (* let17 let0))
(define-fun let23 () Int (+ let22 let21))
(define-fun let24 () Int (* let13 let23))
(define-fun let25 () Int (+ let24 let17))
(define-fun let26 () Int (- let25))
(define-fun let27 () Int (* let10 let26))
(define-fun let28 () Int (+ let27 let25))
(define-fun let29 () Int 4)
(define-fun let30 () Int fresh_pf5_shift_bit2)
(define-fun let31 () Int (* let30 let29))
(define-fun let32 () Int (+ let3 let2 let31))
(define-fun let33 () Bool (= (mod (- let32 let28) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let34 () Int (* let30 let30))
(define-fun let35 () Bool (= (mod (- let34 let30) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let36 () Int (* let1 let1))
(define-fun let37 () Bool (= (mod (- let36 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let38 () Int (* let3 let3))
(define-fun let39 () Bool (= (mod (- let38 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let40 () Bool (and let39 let37 let35 let33))
(define-fun let41 () Int (- let18))
(define-fun let42 () Int (* let18 let0))
(define-fun let43 () Int (+ let42 let41))
(define-fun let44 () Int (* let14 let43))
(define-fun let45 () Int (+ let44 let18))
(define-fun let46 () Int (- let45))
(define-fun let47 () Int (* let11 let46))
(define-fun let48 () Int (+ let47 let45))
(define-fun let49 () Int fresh_pf2_shift_bit2)
(define-fun let50 () Int (* let49 let29))
(define-fun let51 () Int (+ let7 let6 let50))
(define-fun let52 () Bool (= (mod (- let51 let48) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let53 () Int (* let49 let49))
(define-fun let54 () Bool (= (mod (- let53 let49) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let55 () Int (* let5 let5))
(define-fun let56 () Bool (= (mod (- let55 let5) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let57 () Int (* let7 let7))
(define-fun let58 () Bool (= (mod (- let57 let7) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let59 () Bool (and let58 let56 let54 let52))
(define-fun let60 () Bool (and let59 let40 let20))
(define-fun let61 () Bool (=> let60 let9))
(define-fun let62 () Bool (not let61))
(define-fun let7!p () (Poly Int) (PConst fresh_pf0_shift_bit0))
(define-fun let57!p () (Poly Int) (PMul let7!p let7!p))
(define-fun let5!p () (Poly Int) (PConst fresh_pf1_shift_bit1))
(define-fun let55!p () (Poly Int) (PMul let5!p let5!p))
(define-fun let49!p () (Poly Int) (PConst fresh_pf2_shift_bit2))
(define-fun let53!p () (Poly Int) (PMul let49!p let49!p))
(define-fun let0!p () (Poly Int) (PConst 2))
(define-fun let6!p () (Poly Int) (PMul let5!p let0!p))
(define-fun let29!p () (Poly Int) (PConst 4))
(define-fun let50!p () (Poly Int) (PMul let49!p let29!p))
(define-fun let51!p () (Poly Int) (PAdd (PAdd let7!p let6!p) let50!p))
(define-fun let11!p () (Poly Int) (PConst b_def_1_bit1))
(define-fun let14!p () (Poly Int) (PConst b_def_1_bit0))
(define-fun let18!p () (Poly Int) (PConst a_def_1_uint))
(define-fun let42!p () (Poly Int) (PMul let18!p let0!p))
(define-fun let41!p () (Poly Int) (PNeg let18!p))
(define-fun let43!p () (Poly Int) (PAdd let42!p let41!p))
(define-fun let44!p () (Poly Int) (PMul let14!p let43!p))
(define-fun let45!p () (Poly Int) (PAdd let44!p let18!p))
(define-fun let46!p () (Poly Int) (PNeg let45!p))
(define-fun let47!p () (Poly Int) (PMul let11!p let46!p))
(define-fun let48!p () (Poly Int) (PAdd let47!p let45!p))
(define-fun let3!p () (Poly Int) (PConst fresh_pf3_shift_bit0))
(define-fun let38!p () (Poly Int) (PMul let3!p let3!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf4_shift_bit1))
(define-fun let36!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let30!p () (Poly Int) (PConst fresh_pf5_shift_bit2))
(define-fun let34!p () (Poly Int) (PMul let30!p let30!p))
(define-fun let2!p () (Poly Int) (PMul let1!p let0!p))
(define-fun let31!p () (Poly Int) (PMul let30!p let29!p))
(define-fun let32!p () (Poly Int) (PAdd (PAdd let3!p let2!p) let31!p))
(define-fun let10!p () (Poly Int) (PConst b_def_2_bit1))
(define-fun let13!p () (Poly Int) (PConst b_def_2_bit0))
(define-fun let17!p () (Poly Int) (PConst a_def_2_uint))
(define-fun let22!p () (Poly Int) (PMul let17!p let0!p))
(define-fun let21!p () (Poly Int) (PNeg let17!p))
(define-fun let23!p () (Poly Int) (PAdd let22!p let21!p))
(define-fun let24!p () (Poly Int) (PMul let13!p let23!p))
(define-fun let25!p () (Poly Int) (PAdd let24!p let17!p))
(define-fun let26!p () (Poly Int) (PNeg let25!p))
(define-fun let27!p () (Poly Int) (PMul let10!p let26!p))
(define-fun let28!p () (Poly Int) (PAdd let27!p let25!p))
(define-fun let8!p () (Poly Int) (PAdd let7!p let6!p))
(define-fun let4!p () (Poly Int) (PAdd let3!p let2!p))
; native part
(assert (>= fresh_pf4_shift_bit1 0)) ; native 0
(assert (< fresh_pf4_shift_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf3_shift_bit0 0)) ; native 2
(assert (< fresh_pf3_shift_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf1_shift_bit1 0)) ; native 4
(assert (< fresh_pf1_shift_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf0_shift_bit0 0)) ; native 6
(assert (< fresh_pf0_shift_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= b_def_2_bit1 0)) ; native 8
(assert (< b_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= b_def_1_bit1 0)) ; native 10
(assert (< b_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= b_def_2_bit0 0)) ; native 12
(assert (< b_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= b_def_1_bit0 0)) ; native 14
(assert (< b_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= a_def_2_uint 0)) ; native 16
(assert (< a_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= a_def_1_uint 0)) ; native 18
(assert (< a_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf5_shift_bit2 0)) ; native 20
(assert (< fresh_pf5_shift_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf2_shift_bit2 0)) ; native 22
(assert (< fresh_pf2_shift_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert let58) ; native 24
(assert let56) ; native 25
(assert let54) ; native 26
(assert let52) ; native 27
(assert let39) ; native 28
(assert let37) ; native 29
(assert let35) ; native 30
(assert let33) ; native 31
(assert let19) ; native 32
(assert let15) ; native 33
(assert let12) ; native 34
(assert (not let9)) ; native 35
; algebraic part
(assert (eqmodP1 let57!p let7!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 24
(assert (eqmodP1 let55!p let5!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 25
(assert (eqmodP1 let53!p let49!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 26
(assert (eqmodP1 let51!p let48!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 27
(assert (eqmodP1 let38!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 28
(assert (eqmodP1 let36!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 29
(assert (eqmodP1 let34!p let30!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 30
(assert (eqmodP1 let32!p let28!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 31
(assert (eqmodP1 let18!p let17!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 32
(assert (eqmodP1 let14!p let13!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 33
(assert (eqmodP1 let11!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 34
(assert (not (eqmodP1 let8!p let4!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 35
(check-sat)
(exit)
