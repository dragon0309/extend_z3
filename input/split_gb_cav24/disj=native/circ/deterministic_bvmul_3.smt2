; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvmul_3.smt2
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
(declare-fun fresh_pf8_sum_bit2 () Int)
(declare-fun fresh_pf7_sum_bit1 () Int)
(declare-fun fresh_pf6_sum_bit0 () Int)
(declare-fun fresh_pf2_sum_bit2 () Int)
(declare-fun fresh_pf1_sum_bit1 () Int)
(declare-fun fresh_pf0_sum_bit0 () Int)
(declare-fun b_def_2_uint () Int)
(declare-fun b_def_1_uint () Int)
(declare-fun a_def_2_uint () Int)
(declare-fun a_def_1_uint () Int)
(declare-fun fresh_pf11_sum_bit5 () Int)
(declare-fun fresh_pf10_sum_bit4 () Int)
(declare-fun fresh_pf9_sum_bit3 () Int)
(declare-fun fresh_pf5_sum_bit5 () Int)
(declare-fun fresh_pf4_sum_bit4 () Int)
(declare-fun fresh_pf3_sum_bit3 () Int)
(define-fun let0 () Int 4)
(define-fun let1 () Int fresh_pf8_sum_bit2)
(define-fun let2 () Int (* let1 let0))
(define-fun let3 () Int 2)
(define-fun let4 () Int fresh_pf7_sum_bit1)
(define-fun let5 () Int (* let4 let3))
(define-fun let6 () Int fresh_pf6_sum_bit0)
(define-fun let7 () Int (+ let6 let5 let2))
(define-fun let8 () Int fresh_pf2_sum_bit2)
(define-fun let9 () Int (* let8 let0))
(define-fun let10 () Int fresh_pf1_sum_bit1)
(define-fun let11 () Int (* let10 let3))
(define-fun let12 () Int fresh_pf0_sum_bit0)
(define-fun let13 () Int (+ let12 let11 let9))
(define-fun let14 () Bool (= (mod (- let13 let7) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let15 () Int b_def_2_uint)
(define-fun let16 () Int b_def_1_uint)
(define-fun let17 () Bool (= (mod (- let16 let15) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let18 () Int a_def_2_uint)
(define-fun let19 () Int a_def_1_uint)
(define-fun let20 () Bool (= (mod (- let19 let18) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Bool (and let20 let17))
(define-fun let22 () Int (* let18 let15))
(define-fun let23 () Int 32)
(define-fun let24 () Int fresh_pf11_sum_bit5)
(define-fun let25 () Int (* let24 let23))
(define-fun let26 () Int 16)
(define-fun let27 () Int fresh_pf10_sum_bit4)
(define-fun let28 () Int (* let27 let26))
(define-fun let29 () Int 8)
(define-fun let30 () Int fresh_pf9_sum_bit3)
(define-fun let31 () Int (* let30 let29))
(define-fun let32 () Int (+ let6 let5 let2 let31 let28 let25))
(define-fun let33 () Bool (= (mod (- let32 let22) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let34 () Int (* let24 let24))
(define-fun let35 () Bool (= (mod (- let34 let24) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let36 () Int (* let27 let27))
(define-fun let37 () Bool (= (mod (- let36 let27) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let38 () Int (* let30 let30))
(define-fun let39 () Bool (= (mod (- let38 let30) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let40 () Int (* let1 let1))
(define-fun let41 () Bool (= (mod (- let40 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let42 () Int (* let4 let4))
(define-fun let43 () Bool (= (mod (- let42 let4) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let44 () Int (* let6 let6))
(define-fun let45 () Bool (= (mod (- let44 let6) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Bool (and let45 let43 let41 let39 let37 let35 let33))
(define-fun let47 () Int (* let19 let16))
(define-fun let48 () Int fresh_pf5_sum_bit5)
(define-fun let49 () Int (* let48 let23))
(define-fun let50 () Int fresh_pf4_sum_bit4)
(define-fun let51 () Int (* let50 let26))
(define-fun let52 () Int fresh_pf3_sum_bit3)
(define-fun let53 () Int (* let52 let29))
(define-fun let54 () Int (+ let12 let11 let9 let53 let51 let49))
(define-fun let55 () Bool (= (mod (- let54 let47) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let56 () Int (* let48 let48))
(define-fun let57 () Bool (= (mod (- let56 let48) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let58 () Int (* let50 let50))
(define-fun let59 () Bool (= (mod (- let58 let50) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let60 () Int (* let52 let52))
(define-fun let61 () Bool (= (mod (- let60 let52) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let62 () Int (* let8 let8))
(define-fun let63 () Bool (= (mod (- let62 let8) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let64 () Int (* let10 let10))
(define-fun let65 () Bool (= (mod (- let64 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let66 () Int (* let12 let12))
(define-fun let67 () Bool (= (mod (- let66 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let68 () Bool (and let67 let65 let63 let61 let59 let57 let55))
(define-fun let69 () Bool (and let68 let46 let21))
(define-fun let70 () Bool (=> let69 let14))
(define-fun let71 () Bool (not let70))
(define-fun let12!p () (Poly Int) (PConst fresh_pf0_sum_bit0))
(define-fun let66!p () (Poly Int) (PMul let12!p let12!p))
(define-fun let10!p () (Poly Int) (PConst fresh_pf1_sum_bit1))
(define-fun let64!p () (Poly Int) (PMul let10!p let10!p))
(define-fun let8!p () (Poly Int) (PConst fresh_pf2_sum_bit2))
(define-fun let62!p () (Poly Int) (PMul let8!p let8!p))
(define-fun let52!p () (Poly Int) (PConst fresh_pf3_sum_bit3))
(define-fun let60!p () (Poly Int) (PMul let52!p let52!p))
(define-fun let50!p () (Poly Int) (PConst fresh_pf4_sum_bit4))
(define-fun let58!p () (Poly Int) (PMul let50!p let50!p))
(define-fun let48!p () (Poly Int) (PConst fresh_pf5_sum_bit5))
(define-fun let56!p () (Poly Int) (PMul let48!p let48!p))
(define-fun let3!p () (Poly Int) (PConst 2))
(define-fun let11!p () (Poly Int) (PMul let10!p let3!p))
(define-fun let0!p () (Poly Int) (PConst 4))
(define-fun let9!p () (Poly Int) (PMul let8!p let0!p))
(define-fun let29!p () (Poly Int) (PConst 8))
(define-fun let53!p () (Poly Int) (PMul let52!p let29!p))
(define-fun let26!p () (Poly Int) (PConst 16))
(define-fun let51!p () (Poly Int) (PMul let50!p let26!p))
(define-fun let23!p () (Poly Int) (PConst 32))
(define-fun let49!p () (Poly Int) (PMul let48!p let23!p))
(define-fun let54!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let12!p let11!p) let9!p) let53!p) let51!p) let49!p))
(define-fun let19!p () (Poly Int) (PConst a_def_1_uint))
(define-fun let16!p () (Poly Int) (PConst b_def_1_uint))
(define-fun let47!p () (Poly Int) (PMul let19!p let16!p))
(define-fun let6!p () (Poly Int) (PConst fresh_pf6_sum_bit0))
(define-fun let44!p () (Poly Int) (PMul let6!p let6!p))
(define-fun let4!p () (Poly Int) (PConst fresh_pf7_sum_bit1))
(define-fun let42!p () (Poly Int) (PMul let4!p let4!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf8_sum_bit2))
(define-fun let40!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let30!p () (Poly Int) (PConst fresh_pf9_sum_bit3))
(define-fun let38!p () (Poly Int) (PMul let30!p let30!p))
(define-fun let27!p () (Poly Int) (PConst fresh_pf10_sum_bit4))
(define-fun let36!p () (Poly Int) (PMul let27!p let27!p))
(define-fun let24!p () (Poly Int) (PConst fresh_pf11_sum_bit5))
(define-fun let34!p () (Poly Int) (PMul let24!p let24!p))
(define-fun let5!p () (Poly Int) (PMul let4!p let3!p))
(define-fun let2!p () (Poly Int) (PMul let1!p let0!p))
(define-fun let31!p () (Poly Int) (PMul let30!p let29!p))
(define-fun let28!p () (Poly Int) (PMul let27!p let26!p))
(define-fun let25!p () (Poly Int) (PMul let24!p let23!p))
(define-fun let32!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let6!p let5!p) let2!p) let31!p) let28!p) let25!p))
(define-fun let18!p () (Poly Int) (PConst a_def_2_uint))
(define-fun let15!p () (Poly Int) (PConst b_def_2_uint))
(define-fun let22!p () (Poly Int) (PMul let18!p let15!p))
(define-fun let13!p () (Poly Int) (PAdd (PAdd let12!p let11!p) let9!p))
(define-fun let7!p () (Poly Int) (PAdd (PAdd let6!p let5!p) let2!p))
; native part
(assert (>= fresh_pf8_sum_bit2 0)) ; native 0
(assert (< fresh_pf8_sum_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf7_sum_bit1 0)) ; native 2
(assert (< fresh_pf7_sum_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf6_sum_bit0 0)) ; native 4
(assert (< fresh_pf6_sum_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf2_sum_bit2 0)) ; native 6
(assert (< fresh_pf2_sum_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf1_sum_bit1 0)) ; native 8
(assert (< fresh_pf1_sum_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf0_sum_bit0 0)) ; native 10
(assert (< fresh_pf0_sum_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= b_def_2_uint 0)) ; native 12
(assert (< b_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= b_def_1_uint 0)) ; native 14
(assert (< b_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= a_def_2_uint 0)) ; native 16
(assert (< a_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= a_def_1_uint 0)) ; native 18
(assert (< a_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf11_sum_bit5 0)) ; native 20
(assert (< fresh_pf11_sum_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf10_sum_bit4 0)) ; native 22
(assert (< fresh_pf10_sum_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf9_sum_bit3 0)) ; native 24
(assert (< fresh_pf9_sum_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf5_sum_bit5 0)) ; native 26
(assert (< fresh_pf5_sum_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf4_sum_bit4 0)) ; native 28
(assert (< fresh_pf4_sum_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf3_sum_bit3 0)) ; native 30
(assert (< fresh_pf3_sum_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert let67) ; native 32
(assert let65) ; native 33
(assert let63) ; native 34
(assert let61) ; native 35
(assert let59) ; native 36
(assert let57) ; native 37
(assert let55) ; native 38
(assert let45) ; native 39
(assert let43) ; native 40
(assert let41) ; native 41
(assert let39) ; native 42
(assert let37) ; native 43
(assert let35) ; native 44
(assert let33) ; native 45
(assert let20) ; native 46
(assert let17) ; native 47
(assert (not let14)) ; native 48
; algebraic part
(assert (eqmodP1 let66!p let12!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 32
(assert (eqmodP1 let64!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 33
(assert (eqmodP1 let62!p let8!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 34
(assert (eqmodP1 let60!p let52!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 35
(assert (eqmodP1 let58!p let50!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 36
(assert (eqmodP1 let56!p let48!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 37
(assert (eqmodP1 let54!p let47!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 38
(assert (eqmodP1 let44!p let6!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 39
(assert (eqmodP1 let42!p let4!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 40
(assert (eqmodP1 let40!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 41
(assert (eqmodP1 let38!p let30!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 42
(assert (eqmodP1 let36!p let27!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 43
(assert (eqmodP1 let34!p let24!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 44
(assert (eqmodP1 let32!p let22!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 45
(assert (eqmodP1 let19!p let18!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 46
(assert (eqmodP1 let16!p let15!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 47
(assert (not (eqmodP1 let13!p let7!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 48
(check-sat)
(exit)
