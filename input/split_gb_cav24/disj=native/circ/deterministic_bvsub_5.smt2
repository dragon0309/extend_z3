; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvsub_5.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 16/16/16/16 disj 0/0/0/0 neg 1/1/1/1 other 32/0/32/0; selectors 0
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
(declare-fun fresh_pf10_sub_bit4 () Int)
(declare-fun fresh_pf9_sub_bit3 () Int)
(declare-fun fresh_pf8_sub_bit2 () Int)
(declare-fun fresh_pf7_sub_bit1 () Int)
(declare-fun fresh_pf6_sub_bit0 () Int)
(declare-fun fresh_pf4_sub_bit4 () Int)
(declare-fun fresh_pf3_sub_bit3 () Int)
(declare-fun fresh_pf2_sub_bit2 () Int)
(declare-fun fresh_pf1_sub_bit1 () Int)
(declare-fun fresh_pf0_sub_bit0 () Int)
(declare-fun b_def_2_uint () Int)
(declare-fun b_def_1_uint () Int)
(declare-fun a_def_2_uint () Int)
(declare-fun a_def_1_uint () Int)
(declare-fun fresh_pf11_sub_bit5 () Int)
(declare-fun fresh_pf5_sub_bit5 () Int)
(define-fun let0 () Int 16)
(define-fun let1 () Int fresh_pf10_sub_bit4)
(define-fun let2 () Int (* let1 let0))
(define-fun let3 () Int 8)
(define-fun let4 () Int fresh_pf9_sub_bit3)
(define-fun let5 () Int (* let4 let3))
(define-fun let6 () Int 4)
(define-fun let7 () Int fresh_pf8_sub_bit2)
(define-fun let8 () Int (* let7 let6))
(define-fun let9 () Int 2)
(define-fun let10 () Int fresh_pf7_sub_bit1)
(define-fun let11 () Int (* let10 let9))
(define-fun let12 () Int fresh_pf6_sub_bit0)
(define-fun let13 () Int (+ let12 let11 let8 let5 let2))
(define-fun let14 () Int fresh_pf4_sub_bit4)
(define-fun let15 () Int (* let14 let0))
(define-fun let16 () Int fresh_pf3_sub_bit3)
(define-fun let17 () Int (* let16 let3))
(define-fun let18 () Int fresh_pf2_sub_bit2)
(define-fun let19 () Int (* let18 let6))
(define-fun let20 () Int fresh_pf1_sub_bit1)
(define-fun let21 () Int (* let20 let9))
(define-fun let22 () Int fresh_pf0_sub_bit0)
(define-fun let23 () Int (+ let22 let21 let19 let17 let15))
(define-fun let24 () Bool (= (mod (- let23 let13) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let25 () Int b_def_2_uint)
(define-fun let26 () Int b_def_1_uint)
(define-fun let27 () Bool (= (mod (- let26 let25) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let28 () Int a_def_2_uint)
(define-fun let29 () Int a_def_1_uint)
(define-fun let30 () Bool (= (mod (- let29 let28) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Bool (and let30 let27))
(define-fun let32 () Int 32)
(define-fun let33 () Int (- let25))
(define-fun let34 () Int (+ let28 let33 let32))
(define-fun let35 () Int fresh_pf11_sub_bit5)
(define-fun let36 () Int (* let35 let32))
(define-fun let37 () Int (+ let12 let11 let8 let5 let2 let36))
(define-fun let38 () Bool (= (mod (- let37 let34) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let39 () Int (* let35 let35))
(define-fun let40 () Bool (= (mod (- let39 let35) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Int (* let1 let1))
(define-fun let42 () Bool (= (mod (- let41 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let43 () Int (* let4 let4))
(define-fun let44 () Bool (= (mod (- let43 let4) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let45 () Int (* let7 let7))
(define-fun let46 () Bool (= (mod (- let45 let7) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let47 () Int (* let10 let10))
(define-fun let48 () Bool (= (mod (- let47 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let49 () Int (* let12 let12))
(define-fun let50 () Bool (= (mod (- let49 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let51 () Bool (and let50 let48 let46 let44 let42 let40 let38))
(define-fun let52 () Int (- let26))
(define-fun let53 () Int (+ let29 let52 let32))
(define-fun let54 () Int fresh_pf5_sub_bit5)
(define-fun let55 () Int (* let54 let32))
(define-fun let56 () Int (+ let22 let21 let19 let17 let15 let55))
(define-fun let57 () Bool (= (mod (- let56 let53) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let58 () Int (* let54 let54))
(define-fun let59 () Bool (= (mod (- let58 let54) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let60 () Int (* let14 let14))
(define-fun let61 () Bool (= (mod (- let60 let14) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let62 () Int (* let16 let16))
(define-fun let63 () Bool (= (mod (- let62 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let64 () Int (* let18 let18))
(define-fun let65 () Bool (= (mod (- let64 let18) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let66 () Int (* let20 let20))
(define-fun let67 () Bool (= (mod (- let66 let20) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let68 () Int (* let22 let22))
(define-fun let69 () Bool (= (mod (- let68 let22) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let70 () Bool (and let69 let67 let65 let63 let61 let59 let57))
(define-fun let71 () Bool (and let70 let51 let31))
(define-fun let72 () Bool (=> let71 let24))
(define-fun let73 () Bool (not let72))
(define-fun let22!p () (Poly Int) (PConst fresh_pf0_sub_bit0))
(define-fun let68!p () (Poly Int) (PMul let22!p let22!p))
(define-fun let20!p () (Poly Int) (PConst fresh_pf1_sub_bit1))
(define-fun let66!p () (Poly Int) (PMul let20!p let20!p))
(define-fun let18!p () (Poly Int) (PConst fresh_pf2_sub_bit2))
(define-fun let64!p () (Poly Int) (PMul let18!p let18!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf3_sub_bit3))
(define-fun let62!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let14!p () (Poly Int) (PConst fresh_pf4_sub_bit4))
(define-fun let60!p () (Poly Int) (PMul let14!p let14!p))
(define-fun let54!p () (Poly Int) (PConst fresh_pf5_sub_bit5))
(define-fun let58!p () (Poly Int) (PMul let54!p let54!p))
(define-fun let9!p () (Poly Int) (PConst 2))
(define-fun let21!p () (Poly Int) (PMul let20!p let9!p))
(define-fun let6!p () (Poly Int) (PConst 4))
(define-fun let19!p () (Poly Int) (PMul let18!p let6!p))
(define-fun let3!p () (Poly Int) (PConst 8))
(define-fun let17!p () (Poly Int) (PMul let16!p let3!p))
(define-fun let0!p () (Poly Int) (PConst 16))
(define-fun let15!p () (Poly Int) (PMul let14!p let0!p))
(define-fun let32!p () (Poly Int) (PConst 32))
(define-fun let55!p () (Poly Int) (PMul let54!p let32!p))
(define-fun let56!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let22!p let21!p) let19!p) let17!p) let15!p) let55!p))
(define-fun let29!p () (Poly Int) (PConst a_def_1_uint))
(define-fun let26!p () (Poly Int) (PConst b_def_1_uint))
(define-fun let52!p () (Poly Int) (PNeg let26!p))
(define-fun let53!p () (Poly Int) (PAdd (PAdd let29!p let52!p) let32!p))
(define-fun let12!p () (Poly Int) (PConst fresh_pf6_sub_bit0))
(define-fun let49!p () (Poly Int) (PMul let12!p let12!p))
(define-fun let10!p () (Poly Int) (PConst fresh_pf7_sub_bit1))
(define-fun let47!p () (Poly Int) (PMul let10!p let10!p))
(define-fun let7!p () (Poly Int) (PConst fresh_pf8_sub_bit2))
(define-fun let45!p () (Poly Int) (PMul let7!p let7!p))
(define-fun let4!p () (Poly Int) (PConst fresh_pf9_sub_bit3))
(define-fun let43!p () (Poly Int) (PMul let4!p let4!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf10_sub_bit4))
(define-fun let41!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let35!p () (Poly Int) (PConst fresh_pf11_sub_bit5))
(define-fun let39!p () (Poly Int) (PMul let35!p let35!p))
(define-fun let11!p () (Poly Int) (PMul let10!p let9!p))
(define-fun let8!p () (Poly Int) (PMul let7!p let6!p))
(define-fun let5!p () (Poly Int) (PMul let4!p let3!p))
(define-fun let2!p () (Poly Int) (PMul let1!p let0!p))
(define-fun let36!p () (Poly Int) (PMul let35!p let32!p))
(define-fun let37!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let12!p let11!p) let8!p) let5!p) let2!p) let36!p))
(define-fun let28!p () (Poly Int) (PConst a_def_2_uint))
(define-fun let25!p () (Poly Int) (PConst b_def_2_uint))
(define-fun let33!p () (Poly Int) (PNeg let25!p))
(define-fun let34!p () (Poly Int) (PAdd (PAdd let28!p let33!p) let32!p))
(define-fun let23!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let22!p let21!p) let19!p) let17!p) let15!p))
(define-fun let13!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let12!p let11!p) let8!p) let5!p) let2!p))
; native part
(assert (>= fresh_pf10_sub_bit4 0)) ; native 0
(assert (< fresh_pf10_sub_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf9_sub_bit3 0)) ; native 2
(assert (< fresh_pf9_sub_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf8_sub_bit2 0)) ; native 4
(assert (< fresh_pf8_sub_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf7_sub_bit1 0)) ; native 6
(assert (< fresh_pf7_sub_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf6_sub_bit0 0)) ; native 8
(assert (< fresh_pf6_sub_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf4_sub_bit4 0)) ; native 10
(assert (< fresh_pf4_sub_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf3_sub_bit3 0)) ; native 12
(assert (< fresh_pf3_sub_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf2_sub_bit2 0)) ; native 14
(assert (< fresh_pf2_sub_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf1_sub_bit1 0)) ; native 16
(assert (< fresh_pf1_sub_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf0_sub_bit0 0)) ; native 18
(assert (< fresh_pf0_sub_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= b_def_2_uint 0)) ; native 20
(assert (< b_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= b_def_1_uint 0)) ; native 22
(assert (< b_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= a_def_2_uint 0)) ; native 24
(assert (< a_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= a_def_1_uint 0)) ; native 26
(assert (< a_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf11_sub_bit5 0)) ; native 28
(assert (< fresh_pf11_sub_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf5_sub_bit5 0)) ; native 30
(assert (< fresh_pf5_sub_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert let69) ; native 32
(assert let67) ; native 33
(assert let65) ; native 34
(assert let63) ; native 35
(assert let61) ; native 36
(assert let59) ; native 37
(assert let57) ; native 38
(assert let50) ; native 39
(assert let48) ; native 40
(assert let46) ; native 41
(assert let44) ; native 42
(assert let42) ; native 43
(assert let40) ; native 44
(assert let38) ; native 45
(assert let30) ; native 46
(assert let27) ; native 47
(assert (not let24)) ; native 48
; algebraic part
(assert (eqmodP1 let68!p let22!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 32
(assert (eqmodP1 let66!p let20!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 33
(assert (eqmodP1 let64!p let18!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 34
(assert (eqmodP1 let62!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 35
(assert (eqmodP1 let60!p let14!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 36
(assert (eqmodP1 let58!p let54!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 37
(assert (eqmodP1 let56!p let53!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 38
(assert (eqmodP1 let49!p let12!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 39
(assert (eqmodP1 let47!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 40
(assert (eqmodP1 let45!p let7!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 41
(assert (eqmodP1 let43!p let4!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 42
(assert (eqmodP1 let41!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 43
(assert (eqmodP1 let39!p let35!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 44
(assert (eqmodP1 let37!p let34!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 45
(assert (eqmodP1 let29!p let28!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 46
(assert (eqmodP1 let26!p let25!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 47
(assert (not (eqmodP1 let23!p let13!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 48
(check-sat)
(exit)
