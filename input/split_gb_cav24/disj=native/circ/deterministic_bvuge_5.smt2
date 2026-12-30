; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvuge_5.smt2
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
(declare-fun fresh_pf11_cmp_bit5 () Int)
(declare-fun fresh_pf5_cmp_bit5 () Int)
(declare-fun b_def_2_uint () Int)
(declare-fun b_def_1_uint () Int)
(declare-fun a_def_2_uint () Int)
(declare-fun a_def_1_uint () Int)
(declare-fun fresh_pf10_cmp_bit4 () Int)
(declare-fun fresh_pf9_cmp_bit3 () Int)
(declare-fun fresh_pf8_cmp_bit2 () Int)
(declare-fun fresh_pf7_cmp_bit1 () Int)
(declare-fun fresh_pf6_cmp_bit0 () Int)
(declare-fun fresh_pf4_cmp_bit4 () Int)
(declare-fun fresh_pf3_cmp_bit3 () Int)
(declare-fun fresh_pf2_cmp_bit2 () Int)
(declare-fun fresh_pf1_cmp_bit1 () Int)
(declare-fun fresh_pf0_cmp_bit0 () Int)
(define-fun let0 () Int fresh_pf11_cmp_bit5)
(define-fun let1 () Int fresh_pf5_cmp_bit5)
(define-fun let2 () Bool (= (mod (- let1 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let3 () Int b_def_2_uint)
(define-fun let4 () Int b_def_1_uint)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Int a_def_2_uint)
(define-fun let7 () Int a_def_1_uint)
(define-fun let8 () Bool (= (mod (- let7 let6) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Bool (and let8 let5))
(define-fun let10 () Int 32)
(define-fun let11 () Int (- let3))
(define-fun let12 () Int (+ let6 let11 let10))
(define-fun let13 () Int (* let0 let10))
(define-fun let14 () Int 16)
(define-fun let15 () Int fresh_pf10_cmp_bit4)
(define-fun let16 () Int (* let15 let14))
(define-fun let17 () Int 8)
(define-fun let18 () Int fresh_pf9_cmp_bit3)
(define-fun let19 () Int (* let18 let17))
(define-fun let20 () Int 4)
(define-fun let21 () Int fresh_pf8_cmp_bit2)
(define-fun let22 () Int (* let21 let20))
(define-fun let23 () Int 2)
(define-fun let24 () Int fresh_pf7_cmp_bit1)
(define-fun let25 () Int (* let24 let23))
(define-fun let26 () Int fresh_pf6_cmp_bit0)
(define-fun let27 () Int (+ let26 let25 let22 let19 let16 let13))
(define-fun let28 () Bool (= (mod (- let27 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let29 () Int (* let0 let0))
(define-fun let30 () Bool (= (mod (- let29 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Int (* let15 let15))
(define-fun let32 () Bool (= (mod (- let31 let15) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let33 () Int (* let18 let18))
(define-fun let34 () Bool (= (mod (- let33 let18) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let35 () Int (* let21 let21))
(define-fun let36 () Bool (= (mod (- let35 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let37 () Int (* let24 let24))
(define-fun let38 () Bool (= (mod (- let37 let24) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let39 () Int (* let26 let26))
(define-fun let40 () Bool (= (mod (- let39 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Bool (and let40 let38 let36 let34 let32 let30 let28))
(define-fun let42 () Int (- let4))
(define-fun let43 () Int (+ let7 let42 let10))
(define-fun let44 () Int (* let1 let10))
(define-fun let45 () Int fresh_pf4_cmp_bit4)
(define-fun let46 () Int (* let45 let14))
(define-fun let47 () Int fresh_pf3_cmp_bit3)
(define-fun let48 () Int (* let47 let17))
(define-fun let49 () Int fresh_pf2_cmp_bit2)
(define-fun let50 () Int (* let49 let20))
(define-fun let51 () Int fresh_pf1_cmp_bit1)
(define-fun let52 () Int (* let51 let23))
(define-fun let53 () Int fresh_pf0_cmp_bit0)
(define-fun let54 () Int (+ let53 let52 let50 let48 let46 let44))
(define-fun let55 () Bool (= (mod (- let54 let43) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let56 () Int (* let1 let1))
(define-fun let57 () Bool (= (mod (- let56 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let58 () Int (* let45 let45))
(define-fun let59 () Bool (= (mod (- let58 let45) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let60 () Int (* let47 let47))
(define-fun let61 () Bool (= (mod (- let60 let47) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let62 () Int (* let49 let49))
(define-fun let63 () Bool (= (mod (- let62 let49) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let64 () Int (* let51 let51))
(define-fun let65 () Bool (= (mod (- let64 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let66 () Int (* let53 let53))
(define-fun let67 () Bool (= (mod (- let66 let53) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let68 () Bool (and let67 let65 let63 let61 let59 let57 let55))
(define-fun let69 () Bool (and let68 let41 let9))
(define-fun let70 () Bool (=> let69 let2))
(define-fun let71 () Bool (not let70))
(define-fun let53!p () (Poly Int) (PConst fresh_pf0_cmp_bit0))
(define-fun let66!p () (Poly Int) (PMul let53!p let53!p))
(define-fun let51!p () (Poly Int) (PConst fresh_pf1_cmp_bit1))
(define-fun let64!p () (Poly Int) (PMul let51!p let51!p))
(define-fun let49!p () (Poly Int) (PConst fresh_pf2_cmp_bit2))
(define-fun let62!p () (Poly Int) (PMul let49!p let49!p))
(define-fun let47!p () (Poly Int) (PConst fresh_pf3_cmp_bit3))
(define-fun let60!p () (Poly Int) (PMul let47!p let47!p))
(define-fun let45!p () (Poly Int) (PConst fresh_pf4_cmp_bit4))
(define-fun let58!p () (Poly Int) (PMul let45!p let45!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf5_cmp_bit5))
(define-fun let56!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let23!p () (Poly Int) (PConst 2))
(define-fun let52!p () (Poly Int) (PMul let51!p let23!p))
(define-fun let20!p () (Poly Int) (PConst 4))
(define-fun let50!p () (Poly Int) (PMul let49!p let20!p))
(define-fun let17!p () (Poly Int) (PConst 8))
(define-fun let48!p () (Poly Int) (PMul let47!p let17!p))
(define-fun let14!p () (Poly Int) (PConst 16))
(define-fun let46!p () (Poly Int) (PMul let45!p let14!p))
(define-fun let10!p () (Poly Int) (PConst 32))
(define-fun let44!p () (Poly Int) (PMul let1!p let10!p))
(define-fun let54!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let53!p let52!p) let50!p) let48!p) let46!p) let44!p))
(define-fun let7!p () (Poly Int) (PConst a_def_1_uint))
(define-fun let4!p () (Poly Int) (PConst b_def_1_uint))
(define-fun let42!p () (Poly Int) (PNeg let4!p))
(define-fun let43!p () (Poly Int) (PAdd (PAdd let7!p let42!p) let10!p))
(define-fun let26!p () (Poly Int) (PConst fresh_pf6_cmp_bit0))
(define-fun let39!p () (Poly Int) (PMul let26!p let26!p))
(define-fun let24!p () (Poly Int) (PConst fresh_pf7_cmp_bit1))
(define-fun let37!p () (Poly Int) (PMul let24!p let24!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf8_cmp_bit2))
(define-fun let35!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let18!p () (Poly Int) (PConst fresh_pf9_cmp_bit3))
(define-fun let33!p () (Poly Int) (PMul let18!p let18!p))
(define-fun let15!p () (Poly Int) (PConst fresh_pf10_cmp_bit4))
(define-fun let31!p () (Poly Int) (PMul let15!p let15!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf11_cmp_bit5))
(define-fun let29!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let25!p () (Poly Int) (PMul let24!p let23!p))
(define-fun let22!p () (Poly Int) (PMul let21!p let20!p))
(define-fun let19!p () (Poly Int) (PMul let18!p let17!p))
(define-fun let16!p () (Poly Int) (PMul let15!p let14!p))
(define-fun let13!p () (Poly Int) (PMul let0!p let10!p))
(define-fun let27!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let26!p let25!p) let22!p) let19!p) let16!p) let13!p))
(define-fun let6!p () (Poly Int) (PConst a_def_2_uint))
(define-fun let3!p () (Poly Int) (PConst b_def_2_uint))
(define-fun let11!p () (Poly Int) (PNeg let3!p))
(define-fun let12!p () (Poly Int) (PAdd (PAdd let6!p let11!p) let10!p))
; native part
(assert (>= fresh_pf11_cmp_bit5 0)) ; native 0
(assert (< fresh_pf11_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf5_cmp_bit5 0)) ; native 2
(assert (< fresh_pf5_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= b_def_2_uint 0)) ; native 4
(assert (< b_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= b_def_1_uint 0)) ; native 6
(assert (< b_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= a_def_2_uint 0)) ; native 8
(assert (< a_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= a_def_1_uint 0)) ; native 10
(assert (< a_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf10_cmp_bit4 0)) ; native 12
(assert (< fresh_pf10_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf9_cmp_bit3 0)) ; native 14
(assert (< fresh_pf9_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf8_cmp_bit2 0)) ; native 16
(assert (< fresh_pf8_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf7_cmp_bit1 0)) ; native 18
(assert (< fresh_pf7_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf6_cmp_bit0 0)) ; native 20
(assert (< fresh_pf6_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf4_cmp_bit4 0)) ; native 22
(assert (< fresh_pf4_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf3_cmp_bit3 0)) ; native 24
(assert (< fresh_pf3_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf2_cmp_bit2 0)) ; native 26
(assert (< fresh_pf2_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf1_cmp_bit1 0)) ; native 28
(assert (< fresh_pf1_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf0_cmp_bit0 0)) ; native 30
(assert (< fresh_pf0_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert let67) ; native 32
(assert let65) ; native 33
(assert let63) ; native 34
(assert let61) ; native 35
(assert let59) ; native 36
(assert let57) ; native 37
(assert let55) ; native 38
(assert let40) ; native 39
(assert let38) ; native 40
(assert let36) ; native 41
(assert let34) ; native 42
(assert let32) ; native 43
(assert let30) ; native 44
(assert let28) ; native 45
(assert let8) ; native 46
(assert let5) ; native 47
(assert (not let2)) ; native 48
; algebraic part
(assert (eqmodP1 let66!p let53!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 32
(assert (eqmodP1 let64!p let51!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 33
(assert (eqmodP1 let62!p let49!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 34
(assert (eqmodP1 let60!p let47!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 35
(assert (eqmodP1 let58!p let45!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 36
(assert (eqmodP1 let56!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 37
(assert (eqmodP1 let54!p let43!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 38
(assert (eqmodP1 let39!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 39
(assert (eqmodP1 let37!p let24!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 40
(assert (eqmodP1 let35!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 41
(assert (eqmodP1 let33!p let18!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 42
(assert (eqmodP1 let31!p let15!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 43
(assert (eqmodP1 let29!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 44
(assert (eqmodP1 let27!p let12!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 45
(assert (eqmodP1 let7!p let6!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 46
(assert (eqmodP1 let4!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 47
(assert (not (eqmodP1 let1!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 48
(check-sat)
(exit)
